import P27

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

variable {α : Type*} [Fintype α] {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b : α} {β : Bool} {F G : Tone}

namespace Tests39
variable {W : Tone} {r s : ℝ}

def LocalLaw (S : Smooth V I) (i : I) :=
  ∀ {Q U : Tone} {r s : ℝ} {F : Tone}, S.Loud i Q →
    Turns (S.deck i 0) U r Q → Turns (S.deck i 1) U s Q →
    Orders (crown (S.deck i 0) Q) U r F → Orders (crown (S.deck i 1) Q) U s (-F) →
    ∃ j, S.Flank i j ∧ (∀t:ℤ,t=0 ∨ t=1 → crown (S.deck i t) Q = S.plank i j t 0) ∧
    ¬(Orders (S.plank i j 0 0 ∪ S.plank i j 0 1) U r F ∧
      Orders (S.plank i j 1 0 ∪ S.plank i j 1 1) U s (-F))

/-- The primitive facet gap, including points in the affine layer that
are not sites. It suffices to know the maximizing sites of the base. -/
theorem scale (Hj : S.Flank i j) (eq : crown (S.deck i 0) F = S.plank i j 0 0) :
    ∀ x w, S.sl i x = S.sl i w → (F x ≤ F w ↔ S.sl j w ≤ S.sl j x) := by
  obtain ⟨hne,v,hi,hj⟩ := Hj
  obtain ⟨h,k,M⟩ := board_of hne hi hj
  have hv : Summit (S.deck i 0) F v.val := by
    change v.val ∈ crown (S.deck i 0) F
    rw [eq]
    exact ⟨one_site.mpr (vertex v),hi,hj⟩
  have zero (u : I) (iu : i≠u) (ju : j≠u) : F (S.step v u)=0 := by
    have ha : Summit (S.deck i 0) F (v.val+S.step v u) := by
      change v.val+S.step v u ∈ crown (S.deck i 0) F
      rw [eq]
      exact ⟨S.unit_site _ _,S.first_kept hi iu,S.first_kept hj ju⟩
    have he := le_antisymm (hv.2 _ ha.1) (ha.2 _ hv.1)
    rw [map_add] at he
    exact add_eq_left.mp he
  have neg : F (S.step v j)<0 := by
    have hu : v.val+S.step v j ∈ S.deck i 0 := ⟨S.unit_site _ _,S.first_kept hi hne⟩
    by_contra! h
    have hopt : v.val+S.step v j ∈ crown (S.deck i 0) F :=
      ⟨hu,fun y hy=>(hv.2 _ hy).trans (by rw [map_add]; exact le_add_of_nonneg_right h)⟩
    rw [eq] at hopt
    exact zero_ne_one (hopt.2.2.symm.trans (S.first_main hj))
  intro x w e
  rw [M.pitch F x,M.pitch F w,e,zero h M.ih M.jh,zero k M.ik M.jk,
    mul_zero,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero,add_zero,
    add_le_add_iff_left]
  exact ⟨fun hh=>le_of_not_gt (fun l=>hh.not_gt
      (mul_lt_mul_of_neg_right (Int.cast_lt.mpr l) neg)),
    fun hh=>mul_le_mul_of_nonpos_right (Int.cast_le.mpr hh) neg.le⟩

end Tests39

end Oda.Concrete.Smooth
