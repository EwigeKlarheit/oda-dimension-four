import L28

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

def Arch (S:Smooth V I) (i j h:I) := ∃v:V, ∃k,S.Board v i j h k

omit [Fintype I] in
theorem Board.arch (M:S.Board v i j h k) : S.Arch i j h := ⟨v,k,M⟩

omit [Fintype I] in
theorem Arch.side (A:S.Arch i j h) : S.Flank i h:=by
  obtain ⟨_,_,M⟩:=A;exact M.rotate.flank

def foil (S:Smooth V I) (i j:I) (q:I→ℤ) (h:{h//S.Arch i j h}) : Row :=
  ⟨S.row h.val, q h.val-S.height h.val⟩

omit [Fintype I] in
theorem foil_value (S:Smooth V I) (i j:I) (q:I→ℤ) (h:{h//S.Arch i j h}) (p:R4) :
    (S.foil i j q h).r p = (q h.val:ℝ) - (bank S h.val).r p:=by
  rw [bank_real];simp [foil,Row.r,normal];ring

omit [Fintype I] in
theorem foil_site (S:Smooth V I) (i j:I) (q:I→ℤ) (h:{h//S.Arch i j h}) (x:L4) :
    (S.foil i j q h).s x = q h.val - S.sl h.val x:=by
  simp [foil,Row.s,sl];ring

def Mask (S:Smooth V I) (i j:I) (t s:ℤ) (q:I→ℤ) :=
  ∀v:V,∀h k,S.Board v i j h k → ∃ x, S.sl i x=t ∧ S.sl j x=s ∧ S.sl h x=q h ∧
    S.sl k x=q k ∧ ∀ l,S.Arch i j l→S.sl l x≤q l

end Oda.Concrete.Smooth

