import Touch

/-! Two projected tangent steps can be chosen by linear tests when the
projection has rank two. Their determinant is a unit, even at a
nonsimple projected corner. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}

structure Ridge (S : Smooth V I) where
  v : V
  a : I
  b : I
  ha : S.row a v = S.height a
  hb : S.row b v = S.height b

namespace Ridge
variable (R : S.Ridge)
def free (x : R4) := S.normal R.a x = 0 ∧ S.normal R.b x = 0

theorem step_free (i : I) (ha : R.a ≠ i) (hb : R.b ≠ i) :
    R.free (embed (S.step R.v i)) :=
  ⟨S.off_step _ _ _ R.ha ha,S.off_step _ _ _ R.hb hb⟩

theorem test [Fintype I] {x : R4} (hx : R.free x) (u : R4 →ₗ[ℝ] ℝ) (hu : u x ≠ 0) :
    ∃ i, R.free (embed (S.step R.v i)) ∧ u (embed (S.step R.v i)) ≠ 0 := by
  by_contra! h
  apply hu
  rw [S.expansion R.v x,map_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases ha : R.a=i
  · subst i;rw [hx.1,neg_zero,zero_smul,map_zero]
  by_cases hb : R.b=i
  · subst i;rw [hx.2,neg_zero,zero_smul,map_zero]
  rw [map_smul,h _ (R.step_free i ha hb),smul_zero]

end Ridge

namespace Walls
variable (W U T : S.Walls z)

def f := S.normal W.a
def p := S.row W.a

theorem at_vec (v : L4) : W.f (embed v) = (W.p v:ℝ) := extend_at _ _

theorem det [Fintype I] (v : V) (i j : I) :
    -1 ≤ W.p (S.step v i)*U.p (S.step v j) - W.p (S.step v j)*U.p (S.step v i) ∧
      W.p (S.step v i)*U.p (S.step v j) - W.p (S.step v j)*U.p (S.step v i) ≤ 1 := by
  simpa only [p,g,speed,neg_mul_neg] using W.minor U v i j

def onto2 (R : S.Ridge) : Prop := ∀ a b : ℝ, ∃ w, R.free w ∧ W.f w = a ∧ U.f w = b

theorem plane [Fintype I] (R : S.Ridge) (h : W.onto2 U R) :
    ∃ i j, R.free (embed (S.step R.v i)) ∧ R.free (embed (S.step R.v j)) ∧
      W.p (S.step R.v i)*U.p (S.step R.v j) - W.p (S.step R.v j)*U.p (S.step R.v i) = 1 := by
  obtain ⟨u,hu,hu₁,_⟩ := h 1 0
  obtain ⟨i,hi,hi'⟩ := R.test hu W.f (hu₁.trans_ne one_ne_zero)
  obtain ⟨w,hw,hw₁,hw₂⟩ := h 0 1
  let e := embed (S.step R.v i)
  let F := W.f e • U.f - U.f e • W.f
  have h₀ : F w ≠ 0 := by simp [F,hw₁,hw₂,e,hi']
  obtain ⟨j,hj,hj'⟩ := R.test hw F h₀
  simp only [F,e,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,at_vec] at hj'
  have hne : W.p (S.step R.v i)*U.p (S.step R.v j) - U.p (S.step R.v i)*W.p (S.step R.v j) ≠ 0 := by
    exact_mod_cast hj'
  rw [mul_comm (U.p _)] at hne
  have hh := W.det U R.v i j
  by_cases hp : 0 < W.p (S.step R.v i)*U.p (S.step R.v j) - W.p (S.step R.v j)*U.p (S.step R.v i)
  · exact ⟨i,j,hi,hj,by omega⟩
  exact ⟨j,i,hj,hi,by omega⟩

theorem two_lift [Fintype I] (R : S.Ridge) (h : W.onto2 U R) (x y : ℤ) :
    ∃ w : L4, S.row R.a w = 0 ∧ S.row R.b w = 0 ∧ W.p w = x ∧ U.p w = y := by
  obtain ⟨i,j,hi,hj,hd⟩ := W.plane U R h
  let a := S.step R.v i
  let b := S.step R.v j
  have hh {v : L4} (hv : R.free (embed v)) : S.row R.a v = 0 ∧ S.row R.b v = 0 := by
    unfold Ridge.free normal at hv
    rw [extend_at,extend_at] at hv
    exact_mod_cast hv
  change W.p a * U.p b - W.p b * U.p a = 1 at hd
  refine ⟨(x*U.p b-y*W.p b) • a + (y*W.p a-x*U.p a) • b,?_⟩
  have h₁ : R.free (embed a) := hi
  have h₂ : R.free (embed b) := hj
  simp only [map_add,map_zsmul]
  simp only [zsmul_eq_mul,Int.cast_id,(hh h₁).1,(hh h₁).2,
    (hh h₂).1,(hh h₂).2,mul_zero,add_zero,true_and]
  constructor <;> [linear_combination x*hd;linear_combination y*hd]

end Walls
end Oda.Concrete.Smooth
