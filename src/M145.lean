import M144

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {B : CubePt→Bool} {X:CubePt→L4} {N:CubePt→L4→+ℤ} {T:CubePt→ℤ}

namespace Brick
variable {o e f g:L4} {u w:L4→+ℤ} (L:Brick S i X o e f g u w n)
include L
omit [Fintype I] in
theorem colors (H:Balanced B X) :
    (∀q, B (CubePt.rev q) = !B q)
  ∨ (∀q:CubePt, B q=(q.1 ^^ q.2.1 ^^ B (false,false,false)))
  ∨ (∀q:CubePt, B q=(q.1 ^^ q.2.2 ^^ B (false,false,false)))
  ∨ (∀q:CubePt, B q=(q.2.1 ^^ q.2.2 ^^ B (false,false,false))):=by
  have hx : designBit (B (false,false,false)) (B (false,false,true)) (B (false,true,false)) (B (false,true,true)) (B (true,false,false)) (B (true,false,true)) (B (true,true,false)) (B (true,true,true)) = B:= by
    funext ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> rfl
  have h:=six_ties (B (false,false,false)) (B (false,false,true)) (B (false,true,false)) (B (false,true,true)) (B (true,false,false)) (B (true,false,true)) (B (true,true,false)) (B (true,true,true))
    (count_layer H (·.1) L.first L.width1
      (false,false,false) (false,false,true) (false,true,false) (false,true,true) false (by decide) (by decide))
    (count_layer H (·.1) L.first L.width1
      (true,false,false) (true,false,true) (true,true,false) (true,true,true) true (by decide) (by decide))
    (count_layer H (·.2.1) L.middle L.width2
      (false,false,false) (false,false,true) (true,false,false) (true,false,true) false (by decide) (by decide))
    (count_layer H (·.2.1) L.middle L.width2
      (false,true,false) (false,true,true) (true,true,false) (true,true,true) true (by decide) (by decide))
    (count_layer H (·.2.2) L.last L.width3
      (false,false,false) (false,true,false) (true,false,false) (true,true,false) false (by decide) (by decide))
    (count_layer H (·.2.2) L.last L.width3
      (false,false,true) (false,true,true) (true,false,true) (true,true,true) true (by decide) (by decide))
  rw[hx] at h
  exact h
end Brick

end Oda.Concrete.Smooth

