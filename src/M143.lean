import M142

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

def Balanced (B:α→Bool) (X:α→L4):Prop:=
  ∀(n:L4→+ℤ)(t:ℤ),Double X n t→ ∀a b c d :α,Block X n t a b c d →
    (B a).toNat+(B b).toNat+(B c).toNat+(B d).toNat=2

theorem Balanced.reindex (H:Balanced B X) (e:β≃α) : Balanced (B ∘ e) (X ∘ e):=by
  intro n t D a b c d L
  refine H n t ⟨?_,?_,?_⟩ (e a) (e b) (e c) (e d)
    ⟨e.injective.ne L.ab,e.injective.ne L.ac,e.injective.ne L.ad,
     e.injective.ne L.bc,e.injective.ne L.bd,e.injective.ne L.cd,?_⟩
  · intro j;obtain ⟨x,rfl⟩:=e.surjective j; exact D.bound x
  · obtain ⟨x,hx⟩:=D.bottom;exact ⟨e x,hx⟩
  · obtain ⟨x,hx⟩:=D.top;exact ⟨e x,hx⟩
  intro j;obtain ⟨x,rfl⟩:=e.surjective j
  simp only [e.injective.eq_iff];exact L.all x

abbrev CubePt:=Bool×Bool×Bool
def CubePt.rev (q:CubePt):CubePt:=(!q.1,!q.2.1,!q.2.2)
def bitInt (b:Bool):ℤ:=if b then 1 else 0

theorem bit_add_rev (b:Bool) : bitInt b + bitInt (!b) = 1:=by cases b <;> decide
theorem bit_inj: Function.Injective bitInt:=by
  intro a b;cases a <;> cases b <;> decide

def designBit (a b c d e f g h:Bool) (q:CubePt):Bool:=
  if q.1 then if q.2.1 then if q.2.2 then h else g else if q.2.2 then f else e
  else if q.2.1 then if q.2.2 then d else c else if q.2.2 then b else a

def countFour (a b c d:Bool) := a.toNat+b.toNat+c.toNat+d.toNat

theorem six_ties : ∀a b c d e f g h:Bool,
  countFour a b c d=2 → countFour e f g h=2 →
  countFour a b e f=2 → countFour c d g h=2 →
  countFour a c e g=2 → countFour b d f h=2 →
  (∀q:CubePt, designBit a b c d e f g h (CubePt.rev q) = !designBit a b c d e f g h q)
  ∨ (∀q:CubePt, designBit a b c d e f g h q=(q.1 ^^ q.2.1 ^^ a))
  ∨ (∀q:CubePt, designBit a b c d e f g h q=(q.1 ^^ q.2.2 ^^ a))
  ∨ (∀q:CubePt, designBit a b c d e f g h q=(q.2.1 ^^ q.2.2 ^^ a)):=by
  decide

end Oda.Concrete.Smooth

