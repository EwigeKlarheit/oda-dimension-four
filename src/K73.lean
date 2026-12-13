import K72

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Collar
variable {T : Finset I} (L : S.Collar i T)
include L

theorem flat (hi : S.level i v = 0) (hk : k ∈ extra S i T v) :
    S.row i (S.step v k) = 0 ∧ ∀ j ∈ T, S.row j (S.step v k) = 0 := by
  classical
  obtain ⟨_,hn,ht⟩ := extra_iff.mp hk
  have hz := S.coeff_zero hi hn.symm
  obtain ⟨l,hl,_,he⟩ := L.base hi
  have hh (j) (hj : j ∈ T) (hne : j ≠ l) := S.coeff_zero (he _ hj hne)
    (show j ≠ k by rintro rfl;contradiction)
  refine ⟨hz,fun j hj => ?_⟩
  by_cases e : j=l
  · subst j
    have ha := L.zero_sum (S.step v k)
    rw [hz,Finset.sum_eq_single_of_mem l hl hh] at ha;exact ha
  exact hh _ hj e

theorem sole (hm : T.card=3) (hi : S.level i v = 0) (hk : k ∈ extra S i T v)
    {l : I} (hl : l ∈ extra S i T v) : l = k := by
  have hh := L.extra_count hi
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show (extra S i T v).card = 1 by omega)
  rw [hj,Finset.mem_singleton] at hl hk;exact hl.trans hk.symm

theorem line (hm : T.card=3) (hi : S.level i v = 0) (hk : k ∈ extra S i T v)
    (d : L4) (hd : S.row i d = 0) (ht : ∀ l ∈ T, S.row l d = 0) :
    d = (-S.row k d) • S.step v k := by
  apply S.sl_ext v
  intro j hj
  unfold sl
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id]
  by_cases e : j=k
  · subst j;rw [S.coeff_unit hj];ring
  rw [S.coeff_zero hj e,mul_zero]
  by_cases e' : j=i
  · rw [e',hd]
  by_cases h' : j ∈ T
  · rw [ht _ h']
  exact (e (L.sole hm hi hk (extra_iff.mpr ⟨hj,e',h'⟩))).elim


theorem four (hm : T.card=4) : S.Fresh i T := by
  rintro v hv j ⟨⟨w,hw,hj⟩,hne⟩ ht _
  have := Finset.card_pos.mpr (show (extra S i T w).Nonempty from ⟨j,extra_iff.mpr ⟨hj,hne,ht⟩⟩)
  have := L.extra_count hw;omega

end Collar

end Oda.Concrete.Smooth

