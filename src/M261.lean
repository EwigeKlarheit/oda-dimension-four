import M260

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {c d:ℤ}

variable {ξ:Bool}
variable {F G:Tone} {x₀ x₁ y₀ y₁:L4} {r s' k' ρ:ℝ}

omit [Fintype I] in
theorem March.up_axis {δ:Bool} (H:S.March z i δ n t F x y) (P:Pane X n t) (u:L4→+ℤ) (l:ℝ):
    dial P x y (n+u) l=dial P x y u l+l:=by
  have e:=H.height l
  simp only [dial,reachAt,drift_eq,AddMonoidHom.add_apply,asTone_at,P.block.one,Int.cast_add] at *
  linarith only[e,show ((n y:ℝ)+u y-(n x+u x))/((n y:ℝ)-n x)*(t+l-(n x:ℝ)) =
    ((n y:ℝ)-n x)/((n y:ℝ)-n x)*(t+l-(n x:ℝ))+
    ((u y:ℝ)-u x)/((n y:ℝ)-n x)*(t+l-(n x:ℝ)) by ring]

end Oda.Concrete.Smooth

