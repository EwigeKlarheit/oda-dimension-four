import L36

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

def floors (S:Smooth V I) (p:R4) (l:I) := ⌊S.pack p l⌋

def Grid (S:Smooth V I) (i j:I) (t s:ℤ) :=
   ∀v:V,∀h k,S.Board v i j h k→S.Pos i j h k t s 0 0

def Carpet (S:Smooth V I) (i j:I) (t s:ℤ) :=
   ∀v:V,∀h k,S.Board v i j h k→∀a b,a=0∨a=1→b=0∨b=1→S.Pos i j h k t s a b
namespace Board
variable (M : S.Board v i j h k)
include M

theorem puncture {u' v':ℤ} (p:R4) (hi:S.pack p i=t+u') (hj:S.pack p j=s+v')
    (A:∀v:V,∀h k,S.Board v i j h k→S.Pos i j h k u' v' 0 0)
    {q:I→ℤ} (hf:∀h,S.Arch i j h→(q h:ℝ)≤S.pack p h)
    (E:∀v:V,∀h k,S.Board v i j h k → ∃ a b,S.Pos i j h k t s a b ∧ a≤q h ∧ b≤q k)
    (N:S.Mask i j t s q) (H:S.Tender i j t s q):
    ∃x∈S.plank i j t s,p-embed x∈hull V :=by
  obtain ⟨x,hx,he⟩:=M.inside_foil N E H
  refine ⟨x,hx,M.roofed ?_ ?_ A ?_⟩
  · rw [val_reflect,hi,hx.2.1];ring
  · rw [val_reflect,hj,hx.2.2];ring
  intro h ha
  rw [val_reflect];exact sub_nonneg.mpr ((Int.cast_le.mpr (he _ ha)).trans (hf _ ha))

end Board

end Oda.Concrete.Smooth

