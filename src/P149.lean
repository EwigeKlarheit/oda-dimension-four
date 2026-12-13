import P148

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}

namespace Checker
variable (F : Checker S i B X β o e r s H P Q m)

omit [Fintype I] in
theorem expand (h : S.sl i x=S.sl i o) :
    x=o+F.xi x • e+F.yi x • r+F.zi x • s := by
  have h₀ : S.row i (x-o)=0 := by unfold sl at h; rw [map_sub]; omega
  have hx := F.axes.expand _ h₀
  rw [map_sub,map_sub,map_sub] at hx
  unfold xi yi zi
  rw [add_assoc o,add_assoc o,←hx]
  abel

omit [Fintype I] in
theorem value (G : Tone) (h : S.sl i x=S.sl i o) :
    G x = G o + F.xi x * G e + F.yi x * G r + F.zi x * G s := by
  have he := congrArg G (F.expand h)
  simp only [map_add,map_zsmul] at he
  simpa only [zsmul_eq_mul] using he

structure Law (z : L4) (a b : ℝ) : Prop where
  ha : 0<a
  hb : 0<b
  test : ∀ x, S.LowSite z i β x → -a*F.zi x-b*F.yi x < (F.xi x:ℝ)

def test (_F : Checker S i B X β o e r s H P Q m) (N : α → L4 →+ ℤ)
    (j : Fin 8) : Tone := asTone (N (_F.l j))

variable (A : S.Team z i B N T X)
include A F

omit [Fintype I] in
theorem comp (j k : Fin 8) (hne : k ≠ j) :
    F.test N j (X (F.l k)) < F.test N j (X (F.l j)) :=
  Int.cast_lt.mpr (F.strict A j k hne.symm)

omit [Fintype I] in
theorem site_bound (j : Fin 8) (h : B (F.l j)=β) (hx : S.LowSite z i β x) :
    F.test N j o + F.xi x*F.test N j e + F.yi x*F.test N j r + F.zi x*F.test N j s
      < F.test N j (X (F.l j)) := by
  rw [←F.value _ ((Zone.shelf hx).trans (F.origin A).symm)]
  exact Int.cast_lt.mpr ((A.clean _).site (h.symm ▸ hx))

omit [Fintype I] in
theorem lo_test :
    ∃ p q : ℝ, F.Law z p q := by
  let L := F.test N 0
  have h₁ := F.comp A 0 1 (by decide)
  have h₂ := F.comp A 0 2 (by decide)
  have h₃ := F.comp A 0 4 (by decide)
  simp only [F.p0,F.p1,F.p2,F.p4,map_add] at h₁ h₂ h₃
  have he : L e<0 := by unfold L;linarith only [h₁]
  have hr : L r<0 := by unfold L;linarith only [h₂]
  have hs : L s<0 := by unfold L;linarith only [h₃]
  refine ⟨L s/L e,L r/L e,div_pos_of_neg_of_neg hs he,div_pos_of_neg_of_neg hr he,?_⟩
  intro x hx
  have hh := F.site_bound A 0 F.b0 hx
  rw [F.p0] at hh
  by_contra! h
  have hm := mul_le_mul_of_nonpos_right h he.le
  have h₁ := div_mul_cancel₀ (L s) he.ne
  have h₂ := div_mul_cancel₀ (L r) he.ne
  change L o + F.xi x*L e + F.yi x*L r + F.zi x*L s < L o at hh
  linarith only [hh,hm,congrArg (fun t:ℝ=>F.zi x*t) h₁,congrArg (fun t:ℝ=>F.yi x*t) h₂]


end Checker
end LastForty

end Oda.Concrete.Smooth
