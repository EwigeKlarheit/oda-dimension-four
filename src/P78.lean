import P77

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Diagonal
variable (F : Diagonal S i B X β o e r s H P Q a b c d)

def flip : Fin 8 → Fin 8 := ![0,2,1,3,4,6,5,7]
theorem invol : Function.Involutive flip := by intro j;fin_cases j <;> rfl

def exchange : Diagonal S i B X β o r e s H Q P d c b a where
  axes := ⟨F.axes.rf,F.axes.re,F.axes.rg,F.axes.nf,F.axes.ne,F.axes.ng,
    F.axes.wf,F.axes.we,F.axes.wg,F.axes.uf,F.axes.ue,F.axes.ug,
    fun x h=>(F.axes.expand _ h).trans (by abel)⟩
  det := ⟨F.det.D,F.det.C,F.det.B,F.det.A,by rw [mul_comm d,mul_comm c];exact F.det.det⟩
  l := F.l ∘ flip
  inj := F.inj.comp invol.injective
  p0 := F.p0
  p1 := F.p2
  p2 := F.p1
  p3 := by change X (F.l 3)=_;rw [F.p3];abel
  p4 := F.p4
  p5 := by change X (F.l 6)=_;rw [F.p6];abel
  p6 := by change X (F.l 5)=_;rw [F.p5];abel
  p7 := by change X (F.l 7)=_;rw [F.p7];abel
  b0 := F.b0
  b3 := F.b3
  b1 := F.b2
  b2 := F.b1

structure Rows (F : Diagonal S i B X β o e r s H P Q a b c d) (z : L4) where
  A : ℤ
  B₀ : ℤ
  C : ℤ
  D : ℤ
  u : ℤ
  v : ℤ
  loX : 0<A
  loY : 0<B₀
  hiX : 0<C
  hiY : 0<D
  rise : 0<u
  fall : v+C*(a+c-1)+D*(b+d-1)<0
  low : ∀ x, S.LowSite z i β x → 0<A*F.xi x+B₀*F.yi x+u*F.zi x
  high : ∀ x, S.LowSite z i β x → C*(F.xi x-1)+D*(F.yi x-1)+v*F.zi x<0

end Diagonal
end LastForty

end Oda.Concrete.Smooth
