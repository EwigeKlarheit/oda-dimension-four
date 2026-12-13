import J51

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

def bandFee (S : Smooth V I) (i h k : I) (t : ℤ) : ℤ := by
  classical
  exact if t=2 ∧ ¬S.climb i (fun a => a=h ∨ a=k) then 1 else 0

omit [Fintype I] in
theorem fee_sym (S : Smooth V I) (i h k : I) (t : ℤ) :
    S.bandFee i h k t = S.bandFee i k h t := by
  rw [bandFee,show (fun a => a=h ∨ a=k) = (fun a => a=k ∨ a=h) by funext; exact propext or_comm];rfl

omit [Fintype I] in
theorem fee_bound (S : Smooth V I) (i h k : I) (t : ℤ) :
    0 ≤ S.bandFee i h k t ∧ S.bandFee i h k t ≤ 1 := by
  unfold bandFee; split <;> omega

omit [Fintype I] in
theorem fee_one (S : Smooth V I) (i h k : I) : S.bandFee i h k 1 = 0 := by
  simp [bandFee]

omit [Fintype I] in
theorem fee_le (hx : Site V 1 x) (ht : S.sl i x=t) (h k : I) :
    S.bandFee i h k t ≤ S.sl h x + S.sl k x := by
  have ha := (S.sl_iff _).mp hx h;have hb := (S.sl_iff _).mp hx k
  unfold bandFee;split
  · rename_i hw
    by_contra hn
    exact hw.2 ⟨x,hx,by omega,by rintro a (rfl|rfl) <;> omega⟩
  omega

omit [Fintype I] in
theorem bump_small (hx : Site V 1 x) (ht : S.sl i x=t) (h : I) :
    bump S i h t ≤ S.sl h x := by
  by_cases e : t=2
  · rw [e];exact bump_le (S:=S) (i:=i) hx (by omega) h
  simpa [bump,e] using (S.sl_iff _).mp hx h

omit [Fintype I] in
theorem bump_fee (S : Smooth V I) (i h k : I) (t : ℤ) :
    bump S i h t ≤ S.bandFee i h k t := by
  unfold bump bandFee; split
  · rename_i hw
    apply le_of_eq; symm; apply if_pos; refine ⟨hw.1,?_⟩
    rintro ⟨x,hx,ht,he⟩
    exact hw.2 ⟨x,hx,ht,fun a ha => he _ (.inl ha)⟩
  split <;> omega

end Oda.Concrete.Smooth

