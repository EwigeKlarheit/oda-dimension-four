import P41

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty.Grid
open Oda.Exterior.CaseII
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}
variable (F : Grid S i B X β o e r s H P Q 1 0 m 1)
variable {a b u v w l p q : ℝ}

omit [Fintype I] in
theorem Slopes.symm {F : Grid S i B X β o e r s H P Q 1 0 m 1} (M : F.Slopes z a b u v w l p q) :
    F.exchange.Slopes z b a l w v u q p := by
  refine ⟨M.hb,M.ha,by rw [add_comm];exact M.hs,M.hl,M.hw,M.hv,M.hu,M.hq,M.hp,
    ?_,fun x h=>M.one x h,fun x h=>M.ten x h,?_⟩
  · intro x h
    change -q*F.yi x-p*F.zi x<(F.xi x:ℝ)
    linarith only [M.lo _ h]
  intro x h
  change (F.xi x:ℝ)<m+1+(m-b)*(F.yi x-1)+(m-a)*(F.zi x-1)
  linarith only [M.hi _ h]

def test (_F : Grid S i B X β o e r s H P Q 1 0 m 1) (N : α → L4 →+ ℤ)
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
    ∃ p q : ℝ, 0<p ∧ 0<q ∧ 0<F.test N 0 (-(r+s)) ∧
      ∀ x, S.LowSite z i β x → -p*F.zi x-q*F.yi x < (F.xi x:ℝ) := by
  let L := F.test N 0
  have h₁ := F.comp A 0 1 (by decide)
  have h₂ := F.comp A 0 2 (by decide)
  have h₃ := F.comp A 0 4 (by decide)
  simp only [F.p0,F.p1,F.p2,F.p4,map_add] at h₁ h₂ h₃
  have he : L e<0 := by unfold L;linarith only [h₁]
  have hr : L r<0 := by unfold L;linarith only [h₂]
  have hs : L s<0 := by unfold L;linarith only [h₃]
  refine ⟨L s/L e,L r/L e,div_pos_of_neg_of_neg hs he,div_pos_of_neg_of_neg hr he,?_,?_⟩
  · rw [map_neg,map_add];linarith only [h₂,h₃]
  intro x hx
  have hh := F.site_bound A 0 F.b0 hx
  rw [F.p0] at hh
  by_contra! h
  have hm := mul_le_mul_of_nonpos_right h he.le
  have h₁ := div_mul_cancel₀ (L s) he.ne
  have h₂ := div_mul_cancel₀ (L r) he.ne
  change L o + F.xi x*L e + F.yi x*L r + F.zi x*L s < L o at hh
  linarith only [hh,hm,congrArg (fun t:ℝ=>F.zi x*t) h₁,congrArg (fun t:ℝ=>F.yi x*t) h₂]

end LastForty.Grid

end Oda.Concrete.Smooth
