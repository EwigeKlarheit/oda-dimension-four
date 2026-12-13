import L23

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

theorem flank_bounded (S:Smooth V I) (i:I) (d:R4) (hd:d≠0) (hi:S.normal i d=0) :
    ∃j,S.Flank i j ∧ 0<S.normal j d:=by
  classical
  by_contra! h
  have down (f:R4 →ₗ[ℝ] ℝ) : f d ≤ 0 := by
    obtain ⟨v,hv,ht⟩:=Collar.support_base S i f
    rw [S.expansion v d, map_sum]
    apply Finset.sum_nonpos
    intro j _
    by_cases he:j=i
    · rw [he,hi,neg_zero,zero_smul,map_zero]
    by_cases hn:S.level j v=0
    · rw [map_smul,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (h _ ⟨Ne.symm he,v,hv,hn⟩)) (ht _ he)
    simp [step,mt (S.level_zero j v).mpr hn]
  have e (f:R4 →ₗ[ℝ] ℝ): f d=0:= le_antisymm (down f) (neg_nonpos.mp (down (-f)))
  apply hd
  ext j
  exact e (LinearMap.proj j)

structure InnerRim (S:Smooth V I) (i j:I) (p:R4) : Prop where
  side : S.Flank i j
  sum : S.pack p i=1
  tight : S.pack p j=1
  inside : ∀l,S.Flank i l→1≤S.pack p l

theorem Outside.exit (R:S.Outside z i) (d:R4) (hd:d≠0) (hi:S.normal i d=0) :
    ∃ t:ℝ,0<t ∧ ∃j, S.InnerRim i j (embed z+t • d) ∧ 0<S.normal j d:=by
  classical
  let T:= Finset.univ.filter (fun j=>S.Flank i j ∧ 0<S.normal j d)
  let q := fun j=>((S.D z j:ℝ)-1)/S.normal j d
  obtain ⟨k,hk⟩:=S.flank_bounded i d hd hi
  obtain ⟨j,hj,hj'⟩:=Finset.exists_min_image T q
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩⟩
  obtain ⟨hs,hp⟩:=(Finset.mem_filter.mp hj).2
  have high (l) (hl:S.Flank i l) : 3≤(S.D z l:ℝ):=by
    exact_mod_cast (hl.belt R.one R.nonneg R.miss).2
  have hq:0<q j:=div_pos (by linarith [high j hs]) hp
  refine ⟨q j,hq,j,⟨hs,?_,?_,?_⟩,hp⟩
  · rw [pack_shift,pack_int,R.one,hi];simp
  · rw [pack_shift,pack_int,show q j*S.normal j d=(S.D z j:ℝ)-1 from div_mul_cancel₀ _ hp.ne']
    ring
  intro l hl
  rw [pack_shift,pack_int]
  by_cases e:0<S.normal l d
  · have := (le_div_iff₀ e).mp (hj' l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,e⟩))
    linarith only [this]
  linarith only [high l hl,mul_nonpos_of_nonneg_of_nonpos hq.le (le_of_not_gt e)]

end Oda.Concrete.Smooth

