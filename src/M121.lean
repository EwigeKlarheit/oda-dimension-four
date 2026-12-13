import M120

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

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {F' : Tone} {b l : Bool}

variable {g:I} {v₁ v₂:V} {c d a n:ℤ}

namespace Triangle
variable (Y:S.Triangle v v₁ v₂ i k g h j 1 d c)
include Y

variable {D:Swing (S.plank i j 0 0) U r F b} (M:Backed D v h k)
    (O:Orders (S.plank i j 0 0) U r F) (P:Orders (S.plank i j 1 0) U s (-F)) (hd:1≤d)
include M O P hd


theorem row_sign (ha:0≤a) (hb:a≤d):
    U (S.firstSite v i)≤s ↔ U (S.firstSite v i+S.step v h+a • S.step v k)≤s:=by
  have hp:S.firstSite v i ∈ S.plank i j 1 0:=
    ⟨S.unit_site v i,S.first_main M.i0,S.first_kept M.j0 M.ij.symm⟩
  exact Y.spread D (Set.Subset.refl _) O P (Set.Subset.refl _) (Set.Subset.refl _) hp
    M.moves D.high.1 (M.drops (.inl rfl) D.high).1 hd ha hb

theorem different (J:Swing (S.plank i j 1 0) U s (-F) l) (H:Carries J) :
    J.lo≠S.firstSite v i ∧ J.hi≠S.firstSite v i:=by
  have hh:=D.steep J O M.moves
  have hl:=J.low;have hg:=J.high;have hp:=H.gap
  have h₁:=J.cut;have h₂:=J.up
  constructor
  · intro he
    rw[he] at hl hp h₁
    obtain ⟨a,ha,hb,hg⟩:=Y.neighbor (by omega) hh hl hg hp
    exact h₂.not_ge (hg.symm ▸ ((Y.row_sign M O P hd ha hb).mp h₁))
  intro he
  rw[he] at hg hp h₂
  obtain ⟨a,ha,hb,hl⟩:=Y.neighbor (by omega) hh hg hl hp.symm
  exact h₂.not_ge ((Y.row_sign M O P hd ha hb).mpr (hl ▸ h₁))

end Triangle

end Oda.Concrete.Smooth

