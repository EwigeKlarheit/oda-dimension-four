import P170

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}

namespace Sheet
variable (F : Sheet S i B X β o e r s H P Q m)

variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem onto : Function.Surjective F.l := (Fintype.bijective_iff_injective_and_card _).mpr
  ⟨F.inj,by rw [Fintype.card_fin,A.card R]⟩ |>.2

theorem width : Double X Q (Q o) := by
  refine ⟨?_,⟨F.l 0,by rw [F.p0]⟩,F.l 2,by rw [F.p2,map_add,F.axes.wf]⟩
  intro l
  obtain ⟨j,rfl⟩ := F.onto A R l
  fin_cases j <;> simp [-zsmul_eq_mul,F.p0,F.p1,F.p2,F.p3,F.p4,F.p5,F.p6,F.p7,
    F.axes.we,F.axes.wf,F.axes.wg]

def first : Pane X Q (Q o) where
  a := F.l 0
  b := F.l 4
  c := F.l 1
  d := F.l 5
  block := by
    refine ⟨F.inj.ne (by decide),F.inj.ne (by decide),F.inj.ne (by decide),
      F.inj.ne (by decide),F.inj.ne (by decide),F.inj.ne (by decide),?_⟩
    intro l
    obtain ⟨j,rfl⟩ := F.onto A R l
    rw [F.inj.eq_iff,F.inj.eq_iff,F.inj.eq_iff,F.inj.eq_iff]
    fin_cases j <;> simp [-zsmul_eq_mul,F.p0,F.p1,F.p2,F.p3,F.p4,F.p5,F.p6,F.p7,
      F.axes.we,F.axes.wf,F.axes.wg]
  corner := by rw [F.p0,F.p1,F.p4,F.p5];abel

def next : Pane X (-Q) (-(Q o+1)) where
  a := F.l 2
  b := F.l 6
  c := F.l 3
  d := F.l 7
  block := by
    refine ⟨F.inj.ne (by decide),F.inj.ne (by decide),F.inj.ne (by decide),
      F.inj.ne (by decide),F.inj.ne (by decide),F.inj.ne (by decide),?_⟩
    intro l
    obtain ⟨j,rfl⟩ := F.onto A R l
    rw [F.inj.eq_iff,F.inj.eq_iff,F.inj.eq_iff,F.inj.eq_iff]
    fin_cases j <;> simp [-zsmul_eq_mul,F.p0,F.p1,F.p2,F.p3,F.p4,F.p5,F.p6,F.p7,
      F.axes.we,F.axes.wf,F.axes.wg]
  corner := by rw [F.p2,F.p3,F.p6,F.p7];abel

end Sheet
end LastForty

end Oda.Concrete.Smooth
