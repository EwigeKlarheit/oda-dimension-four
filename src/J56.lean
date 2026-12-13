import J55

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
def Corner (S : Smooth V I) (i j : I) := {a : I × I // ∃ v : V, S.Board v i j a.1 a.2}

instance : Fintype (S.Corner i j) := by
  classical
  exact inferInstanceAs (Fintype {a : I × I //
    ∃ v : V, S.Board v i j a.1 a.2})

def slot (S : Smooth V I) (i j : I) (t : ℤ) (a : S.Corner i j × Bool) : Row :=
  let h := a.1.val.1
  let k := a.1.val.2
  if a.2 then ⟨-S.row h + -S.row k, S.height h + S.height k - S.bandFee i h k t⟩
  else ⟨-S.row h,S.height h - bump S i h t⟩

omit [Fintype I] in
theorem slot_h (a : S.Corner i j) (t : ℤ) (p : R4) :
    (S.slot i j t (a,false)).r p = (bank S a.val.1).r p - bump S i a.val.1 t := by
  simp [slot,bank,Row.r];ring

omit [Fintype I] in
theorem slot_sum (a : S.Corner i j) (t : ℤ) (p : R4) :
    (S.slot i j t (a,true)).r p =
        (bank S a.val.1).r p + (bank S a.val.2).r p - S.bandFee i a.val.1 a.val.2 t := by
  simp [slot,bank,Row.r];ring

omit [Fintype I] in
theorem slot_h_int (a : S.Corner i j) (t : ℤ) (x : L4) :
    (S.slot i j t (a,false)).s x = S.sl a.val.1 x - bump S i a.val.1 t := by
  simp [slot,sl,Row.s];ring

omit [Fintype I] in
theorem slot_sum_int (a : S.Corner i j) (t : ℤ) (x : L4) :
    (S.slot i j t (a,true)).s x =
        S.sl a.val.1 x + S.sl a.val.2 x - S.bandFee i a.val.1 a.val.2 t := by
  simp [slot,sl,Row.s];ring

omit [Fintype I] in
theorem slot_bound (hx : Site V 1 x) (ht : S.sl i x=t) (a : S.Corner i j × Bool) :
    0 ≤ (S.slot i j t a).s x := by
  rcases a with ⟨a,_|_⟩
  · rw [slot_h_int]; exact sub_nonneg.mpr (bump_small hx ht _)
  rw [slot_sum_int];exact sub_nonneg.mpr (fee_le hx ht _ _)

end Oda.Concrete.Smooth

