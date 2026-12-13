import M89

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

namespace Roof
variable (M:S.Roof v i j h k Q)
include M

theorem crown_eq (ht:t=0 ∨ t=1) (h₁:Q (S.step v h)=0) (h₂:Q (S.step v k)=0):
    crown (S.deck i t) Q = S.plank i j t 0:=by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1.1,hx.1.2,(M.flats ht hx).1⟩
  intro hx
  refine ⟨⟨hx.1,hx.2.1⟩,fun y hy=>(M.bound hy).trans_eq ?_⟩
  rw[M.pitch Q x,hx.2.1,hx.2.2,h₁,h₂];ring

theorem facets (hx:Turns (S.deck i 0) U r Q) (hy:Turns (S.deck i 1) U s Q)
    (A:Orders (crown (S.deck i 0) Q) U r F) (E:Orders (crown (S.deck i 1) Q) U s (-F)) :
    (∀t:ℤ,t=0 ∨ t=1 → crown (S.deck i t) Q = S.plank i j t 0) ∧
    (∀t:ℤ,∀x∈S.deck i t,Q x=Q v+t*Q (S.step v i)+S.sl j x*Q (S.step v j)):=by
  have h₁:=M.angle hx hy A E
  have h₂:=M.swap.angle hx hy A E
  refine ⟨fun _ ht=>M.crown_eq ht h₁ h₂,fun t x he=>?_⟩
  rw[M.pitch Q x,he.2,h₁,h₂];ring

end Roof

end Oda.Concrete.Smooth

