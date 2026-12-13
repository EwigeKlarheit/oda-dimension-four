import P145

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}

/-- Case I of (124). The coordinate rows P,Q,H read Y,S,Z and
the four designated contacts have indices 0,3,5,6. -/
structure Checker (S : Smooth V I) (i : I) (B : α → Bool) (X : α → L4)
    (β : Bool) (o e r s : L4) (H P Q : L4 →+ ℤ) (m : ℤ) where
  axes : S.Triad i H e r s P Q
  hm : 1≤m
  l : Fin 8 → α
  inj : Function.Injective l
  p0 : X (l 0) = o
  p1 : X (l 1) = o+e
  p2 : X (l 2) = o+r
  p3 : X (l 3) = o+e+r
  p4 : X (l 4) = o+s
  p5 : X (l 5) = o+s+e
  p6 : X (l 6) = o+s+m • e+r
  p7 : X (l 7) = o+s+e+m • e+r
  b0 : B (l 0) = β
  b3 : B (l 3) = β
  b5 : B (l 5) = β
  b6 : B (l 6) = β

namespace Checker
variable (F : Checker S i B X β o e r s H P Q m)

def xi (_F : Checker S i B X β o e r s H P Q m) (x : L4) := P x - P o
def yi (_F : Checker S i B X β o e r s H P Q m) (x : L4) := Q x - Q o
def zi (_F : Checker S i B X β o e r s H P Q m) (x : L4) := H x - H o

def exchange : Checker S i B X β o e s r Q P H m where
  axes := ⟨F.axes.re,F.axes.rg,F.axes.rf,F.axes.we,F.axes.wg,F.axes.wf,
    F.axes.ue,F.axes.ug,F.axes.uf,F.axes.ne,F.axes.ng,F.axes.nf,
    fun x h=>(F.axes.expand _ h).trans (by abel)⟩
  hm := F.hm
  l := F.l ∘ Grid.flipIx
  inj := F.inj.comp Grid.flipFlip.injective
  p0 := F.p0
  p1 := F.p1
  p2 := F.p4
  p3 := by change X (F.l 5)=_;rw [F.p5];abel
  p4 := F.p2
  p5 := by change X (F.l 3)=_;rw [F.p3];abel
  p6 := by change X (F.l 6)=_;rw [F.p6];abel
  p7 := by change X (F.l 7)=_;rw [F.p7];abel
  b0 := F.b0
  b3 := F.b5
  b5 := F.b3
  b6 := F.b6

end Checker
end LastForty

end Oda.Concrete.Smooth
