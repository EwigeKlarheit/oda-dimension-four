import M101
import M102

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

def SignedAt (U:Tone) (r:ℝ) (b:Bool) (x:L4) := if b then r<U x else U x≤r

def directed (b:Bool) (F:Tone):Tone:=if b then F else -F

def tips (D:∀b,Swing A U r F b) (l:Bool) := Set.range fun b=>(D b).which l

structure RailEnd (D:∀b,Swing A U r F b) (w:Swing E U s F' l) (p:L4):Prop where
  left : p∈A
  right : p+w.step∈A
  above : SignedAt U r l p
  below : SignedAt U r l (p+w.step)
  cap : ∀b,directed l w.forward ((D b).which l)≤directed l w.forward p

namespace Swing
variable (D:Swing A U r F b) (J:Swing E U s F' l)

theorem isTip:D.which l∈A ∧ SignedAt U r l (D.which l):=by
  cases l
  · exact ⟨D.low.1,D.cut⟩
  exact ⟨D.high.1,D.up⟩

theorem orders (P:Orders E U s (-F)):Orders E U s D.forward:=by
  intro x hx y hy
  rw[forward,spur_at,spur_at]
  have he:=P x hx y hy
  rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply] at he
  linarith only [he,mul_lt_mul_of_pos_left (hy.2.trans_lt hx.2) D.pos]

end Swing

end Oda.Concrete.Smooth

