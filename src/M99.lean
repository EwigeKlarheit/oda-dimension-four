import M98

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

def spur (U F:Tone) (a:ℝ) : Tone:=tip (-F) U a
def aiming (U F:Tone) (b:Bool) (a:ℝ) : Tone :=
  if b then spur U F a else -spur U F a

theorem spur_at (U F:Tone) (a:ℝ) (x:L4):spur U F a x= -F x+a*U x:=rfl

structure Swing (A:Set L4) (U:Tone) (r:ℝ) (F:Tone) (b:Bool) where
  lo:L4
  hi:L4
  rate:ℝ
  pos:0<rate
  low:Summit A (aiming U F b rate) lo
  high:Summit A (aiming U F b rate) hi
  cut:U lo≤r
  up:r<U hi

namespace Swing
variable {w:Bool} (D:Swing A U r F w)

def step:=D.hi-D.lo
def forward:=spur U F D.rate

theorem move: D.lo+D.step=D.hi:=by unfold step;abel

theorem inc : 0<U D.step:=by rw[step,map_sub];exact sub_pos.mpr (D.cut.trans_lt D.up)
theorem inc' (O:Orders A U r F):0<F D.step:=by
  rw[step,map_sub];exact sub_pos.mpr (O _ ⟨D.high.1,D.up⟩ _ ⟨D.low.1,D.cut⟩)

theorem sideeq : D.forward D.step=0:=by
  have h₁:=D.low.2 _ D.high.1
  have h₂:=D.high.2 _ D.low.1
  rw[step,map_sub,sub_eq_zero,forward]
  have hh:=le_antisymm h₁ h₂
  cases w <;> simpa [aiming] using hh

theorem against {v:Bool} (J:Swing E U s (-F) v) (P:Orders E U s (-F)):0<D.forward J.step:=by
  rw[forward,spur_at]
  exact add_pos (J.inc' P) (mul_pos D.pos J.inc)

end Swing

end Oda.Concrete.Smooth

