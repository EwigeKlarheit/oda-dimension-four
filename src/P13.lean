import P12

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

/-- The oriented eight contacts in §39; e,r are the bottom plane
axes and s the shear-corrected vertical step. Only four colors are needed. -/
structure Square (S : Smooth V I) (i : I) (B : α → Bool) (X : α → L4)
    (β : Bool) (o e r s : L4) (H P Q : L4 →+ ℤ) (a b c d : ℤ) where
  axes : S.Triad i H e r s P Q
  det : Basis a b c d
  l : Fin 8 → α
  inj : Function.Injective l
  p0 : X (l 0) = o
  p1 : X (l 1) = o+e
  p2 : X (l 2) = o+r
  p3 : X (l 3) = o+e+r
  p4 : X (l 4) = o+s
  p5 : X (l 5) = o+s+a • e+b • r
  p6 : X (l 6) = o+s+c • e+d • r
  p7 : X (l 7) = o+s+a • e+b • r+c • e+d • r
  b0 : B (l 0) = β
  b3 : B (l 3) = β
  b5 : B (l 5) = β
  b7 : B (l 7) = β

namespace Square
variable (F : Square S i B X β o e r s H P Q a b c d)

def xi (_F : Square S i B X β o e r s H P Q a b c d) (x : L4) := P x - P o
def yi (_F : Square S i B X β o e r s H P Q a b c d) (x : L4) := Q x - Q o
def zi (_F : Square S i B X β o e r s H P Q a b c d) (x : L4) := H x - H o
def ui (x : L4) := d*F.xi x-c*F.yi x
def ti (x : L4) := -b*F.xi x+a*F.yi x
def ji (x : L4) := F.ui x+(d-1)*F.zi x

def W (x : L4) := F.zi x=0 ∧ F.xi x≤0 ∧ 1≤F.yi x
def D (x : L4) := F.zi x≤0 ∧ 1≤F.xi x ∧ F.yi x≤F.zi x*(b+d-1)

def Band (z : L4) :=
  ∀ x, S.LowSite z i β x → F.zi x≤0 → F.W x ∨ F.D x

def Reach (z : L4) (t : ℤ) :=
  ∃ x, S.LowSite z i β x ∧ 1≤F.zi x ∧ t<F.ji x

def Lift (z : L4) :=
  (∀ x, S.LowSite z i β x → F.zi x=0 → F.ji x≤d) →
  (∀ x, S.LowSite z i β x → F.zi x<0 → d+1≤F.ji x) → F.Reach z (d+1)

def diag (_F : Square S i B X β o e r s H P Q a b c d) (R : L4 →+ ℤ) := a*R e+b*R r
def side (_F : Square S i B X β o e r s H P Q a b c d) (R : L4 →+ ℤ) := c*R e+d*R r

omit [Fintype I] in
theorem xy (x : L4) : a*F.ui x+c*F.ti x=F.xi x ∧ b*F.ui x+d*F.ti x=F.yi x := by
  unfold ui ti
  constructor
  · linear_combination F.xi x * F.det.det
  linear_combination F.yi x * F.det.det

omit [Fintype I] in
theorem expand (h : S.sl i x=S.sl i o) :
    x=o+F.xi x • e+F.yi x • r+F.zi x • s := by
  have h₀ : S.row i (x-o)=0 := by unfold sl at h; rw [map_sub]; omega
  have hx := F.axes.expand _ h₀
  rw [map_sub,map_sub,map_sub] at hx
  unfold xi yi zi
  rw [add_assoc o,add_assoc o,←hx]
  abel

omit [Fintype I] in
theorem eval (R : L4 →+ ℤ) (h : S.sl i x=S.sl i o) :
    R x - R o = F.diag R*F.ui x+F.side R*F.ti x+R s*F.zi x := by
  have hm := congrArg R (F.expand h)
  simp only [map_add,map_zsmul] at hm
  simp only [zsmul_eq_mul,Int.cast_id] at hm
  unfold diag side
  linear_combination hm - R e*(F.xy x).1 - R r*(F.xy x).2

end Square
end LastForty

end Oda.Concrete.Smooth
