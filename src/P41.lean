import P40
import ExteriorCases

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

/-- §41 in coordinates x=Y+m(1−Z−S), y=1−S, z=1−Z. -/
def flipIx : Fin 8 → Fin 8 := ![0,1,4,5,2,3,6,7]
theorem flipFlip : Function.Involutive flipIx := by intro j;fin_cases j <;> rfl

def exchange : Grid S i B X β o e s r Q P H 1 0 m 1 where
  axes := ⟨F.axes.re,F.axes.rg,F.axes.rf,F.axes.we,F.axes.wg,F.axes.wf,
    F.axes.ue,F.axes.ug,F.axes.uf,F.axes.ne,F.axes.ng,F.axes.nf,
    fun x h=>(F.axes.expand _ h).trans (by abel)⟩
  ha := F.ha
  hb := F.hb
  hc := F.hc
  hd := F.hd
  det := F.det
  l := F.l ∘ flipIx
  inj := F.inj.comp flipFlip.injective
  p0 := F.p0
  p1 := F.p1
  p2 := F.p4
  p3 := by change X (F.l 5)=_;rw [F.p5,one_smul,zero_smul];abel
  p4 := F.p2
  p5 := by change X (F.l 3)=_;rw [F.p3,one_smul,zero_smul];abel
  p6 := by change X (F.l 6)=_;rw [F.p6,one_smul,one_smul];abel
  p7 := by change X (F.l 7)=_;rw [F.p7,one_smul,one_smul,zero_smul,zero_smul];abel
  b0 := F.b0
  b3 := F.b5
  b5 := F.b3
  b7 := F.b7

def Xten (z : L4) := ∃ x, S.LowSite z i β x ∧ F.zi x<0 ∧ 1≤F.yi x
def Xboth (z : L4) := ∃ x, S.LowSite z i β x ∧ F.zi x<0 ∧ F.yi x≤0

/-- The eight slopes in (154), before any geometric argument. -/
structure Slopes (F : Grid S i B X β o e r s H P Q 1 0 m 1)
    (z : L4) (a b u v w l p q : ℝ) : Prop where
  ha : 0<a
  hb : 0<b
  hs : (m:ℝ)<a+b
  hu : 0<u
  hv : 0<v
  hw : 0<w
  hl : 0<l
  hp : 0<p
  hq : 0<q
  lo : ∀ x, S.LowSite z i β x → -p*F.zi x-q*F.yi x < (F.xi x:ℝ)
  ten : ∀ x, S.LowSite z i β x → (F.xi x:ℝ)<1+(m+u)*F.zi x+v*(1-F.yi x)
  one : ∀ x, S.LowSite z i β x → (F.xi x:ℝ)<1+(m+l)*F.yi x+w*(1-F.zi x)
  hi : ∀ x, S.LowSite z i β x → (F.xi x:ℝ)<m+1+(m-a)*(F.zi x-1)+(m-b)*(F.yi x-1)

end LastForty.Grid

end Oda.Concrete.Smooth
