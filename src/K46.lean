import K45

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem faceted (hx : x ∈ S.plank i j t r) : S.Faced i j t r (embed x) := by
  refine ⟨by rw [Board.bank_at,hx.2.1],by rw [Board.bank_at,hx.2.2],fun a => ?_⟩
  rw [Row.at_int];exact_mod_cast rail_bound hx a
namespace Board
variable (M : S.Board v i j h k)
include M

theorem rail_side {p : R4} (hne : (S.plank i j t r).Nonempty) (hp : S.Faced i j t r p) {R : Row}
    (hc : ∀ x ∈ S.plank i j t r, 0 ≤ R.s x) (he : R.r p=0) (f : R4 →ₗ[ℝ] ℝ) :
    ∃ x ∈ S.plank i j t r, R.s x=0 ∧ f p ≤ f (embed x) := by
  classical
  obtain ⟨a,ha,_⟩ := M.rail_top hp hne f
  let F := (S.plank_fin i j t r).toFinset
  have hn : F.Nonempty := ⟨a,((S.plank_fin i j t r).mem_toFinset).mpr ha⟩
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image F (fun y => f (embed y)) hn
  let m := 1 + |f (embed b)-f p|
  have hm : f (embed b)-f p < m := by unfold m; linarith [le_abs_self (f (embed b)-f p)]
  have hm' : 0 ≤ m := by unfold m;positivity
  obtain ⟨x,hx,hf⟩ := M.rail_top hp hne (f-m • extend R.n)
  have h₁ := hb _ (((S.plank_fin i j t r).mem_toFinset).mpr hx)
  have hh : R.r (embed x) = R.s x := R.at_int _
  unfold Row.r at he hh
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hf
  have he' : R.s x=0 := by
    by_contra hw
    have hu : (1:ℝ) ≤ (R.s x:ℝ) := by exact_mod_cast (show 1 ≤ R.s x from
      Int.add_one_le_iff.mpr (lt_of_le_of_ne (hc _ hx) (Ne.symm hw)))
    have hh' : 1 ≤ extend R.n (embed x) - extend R.n p := by linarith
    have hd := le_mul_of_one_le_right hm' hh'
    linarith
  rw [he',Int.cast_zero] at hh
  exact ⟨x,hx,he',by nlinarith⟩

theorem rail_actual {x : L4} (hne : (S.plank i j t r).Nonempty) (hp : S.Faced i j t r (embed x)) : x ∈ S.plank i j t r := by
  refine ⟨(S.sl_iff x).mpr ?_,?_,?_⟩
  · intro k
    obtain ⟨y,hy,he⟩ := M.rail_top hp hne (S.normal k)
    simp only [normal,extend_at] at he
    have h : S.row k x ≤ S.row k y := by exact_mod_cast he
    have hm := (S.sl_iff y).mp hy.1 k
    unfold sl at hm ⊢;omega
  · have := hp.1;rw [Row.at_int,bank_int] at this; exact_mod_cast this
  have := hp.2.1;rw [Row.at_int,bank_int] at this;exact_mod_cast this

end Board

end Oda.Concrete.Smooth

