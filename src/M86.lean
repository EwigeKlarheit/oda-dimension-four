import M85

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

namespace Roof
variable (M:S.Roof v i j h k Q)
include M

omit [Fintype I] in
theorem swap : S.Roof v i j k h Q:=⟨M.toBoard.swap,M.down,M.last,M.flat⟩

theorem bound {x:L4} (hx:x∈S.deck i t) : Q x≤Q v+t*Q (S.step v i):=by
  have h₁:= (S.sl_iff _).mp hx.1
  rw [M.pitch Q x,hx.2]
  exact le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (Int.cast_nonneg (h₁ _)) M.last)) (le_trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (Int.cast_nonneg (h₁ _)) M.flat))
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Int.cast_nonneg (h₁ _)) M.down.le)))

theorem top (ht:t=0 ∨ t=1):∃x∈S.deck i t,Q x=Q v+t*Q (S.step v i):=by
  rcases ht with rfl|rfl
  · exact ⟨v,⟨one_site.mpr (vertex v),M.i0⟩,by simp⟩
  exact ⟨S.firstSite v i,⟨S.unit_site v i,S.first_main M.i0⟩,by simp[firstSite]⟩

theorem roof_eq (ht:t=0 ∨ t=1) (hx:Summit (S.deck i t) Q x):Q x=Q v+t*Q (S.step v i):=by
  obtain ⟨y,hy,he⟩:=M.top ht
  exact le_antisymm (M.bound hx.1) (he.symm.trans_le (hx.2 _ hy))

end Roof

end Oda.Concrete.Smooth

