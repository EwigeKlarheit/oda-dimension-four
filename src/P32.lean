import P31
import M138

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

variable {α : Type*} [Fintype α] {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b : α} {β : Bool} {F G : Tone}

namespace Tests39
variable {W : Tone} {r s : ℝ}

variable {D : L4 → Prop} {τ : ℤ}

/-- Primitive scale and reflection give a direct application of §28.2. -/
theorem no_gate (A : S.Team z i B N T X) (R : S.Outside z i)
    (K : Gate S z i (B a) H J (X a) τ D) (M : Away S z i B X a D)
    (height : ∀ b, H (X a)≤H (X b)) : False := by
  obtain ⟨_,_,_,_,_,C⟩ := disk A R K M height
  apply C.impossible A R
  intro _ _ _ _ _ hq hx hy ha he
  exact S.local_planes R hq hx hy ha he

end Tests39

end Oda.Concrete.Smooth
