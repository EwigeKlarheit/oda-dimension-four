import P94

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

include F in
omit [Fintype I] in
theorem plane_back :
    d • (a • e+b • r)+b • (-(c • e+d • r))=e ∧
    c • (a • e+b • r)+a • (-(c • e+d • r))= -r := by
  have he := F.det.det
  constructor
  · have h : (a*d-b*c) • e=e := by rw [he,one_smul]
    rw [sub_smul] at h
    simp only [smul_add,smul_neg,smul_smul,mul_comm d]
    exact Eq.trans (by abel) h
  have h : -((a*d-b*c) • r)= -r := by rw [he,one_smul]
  rw [sub_smul] at h
  simp only [smul_add,smul_neg,smul_smul,mul_comm c]
  exact Eq.trans (by abel) h

def topMap : Fin 8 → Fin 8 := ![6,7,4,5,2,3,0,1]

theorem topMap_invol : Function.Involutive topMap := by intro j;fin_cases j <;> rfl

variable {δ : Bool}

/-- The lattice coordinate transformation (127) exchanging the levels. -/
def top (p : F.Extreme δ) : Diagonal S i B X δ (o+s+c • e+d • r)
    (a • e+b • r) (-(c • e+d • r)) (-s-c • e+(1-d) • r) (-H)
    (d • P-c • Q-c • H) (b • P-a • Q+(1-a) • H) d b c a where
  axes := F.top_axes
  det := ⟨F.det.D,F.det.B,F.det.C,F.det.A,by rw [mul_comm d];exact F.det.det⟩
  l := F.l ∘ topMap
  inj := F.inj.comp topMap_invol.injective
  p0 := F.p6
  p1 := by change X (F.l 7)=_;rw [F.p7];abel
  p2 := by change X (F.l 4)=_;rw [F.p4];abel
  p3 := by change X (F.l 5)=_;rw [F.p5];abel
  p4 := by change X (F.l 2)=_;rw [F.p2,sub_smul,one_smul];abel
  p5 := by
    change X (F.l 3)=_
    rw [F.p3,add_assoc _ (d • _) (b • _),F.plane_back.1,sub_smul,one_smul]
    abel
  p6 := by
    change X (F.l 0)=_
    rw [F.p0,add_assoc _ (c • (a • e+b • r)) (a • _),F.plane_back.2,sub_smul,one_smul]
    abel
  p7 := by
    change X (F.l 1)=_
    rw [F.p1,add_assoc _ (d • _) (b • _),F.plane_back.1,
      add_assoc _ (c • (a • e+b • r)) (a • _),F.plane_back.2,sub_smul,one_smul]
    abel
  b0 := p.1
  b3 := p.2.1
  b1 := p.2.2.2
  b2 := p.2.2.1

end Diagonal
end LastForty

end Oda.Concrete.Smooth
