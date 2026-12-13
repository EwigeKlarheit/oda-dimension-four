import M100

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

omit [Fintype I] in
theorem Stride.back (H:Stride (S.plank i j t m) x f)
    (hz:Summit (S.plank i j t m) U x) (hf:S.Walk i j f) (h:0<U f):
    x-f∈S.plank i j t m:=(H.down hz h).plank hz.1 hf

omit [Fintype I] in
theorem Stride.next (H:Stride (S.plank i j t m) x f)
    (hz:Summit (S.plank i j t m) (-U) x) (hf:S.Walk i j f) (h:0<U f):
    x+f∈S.plank i j t m:=by
  rw[←sub_neg_eq_add]
  exact H.neg.back hz hf.neg (by simpa using h)

namespace Swing
variable {w b:Bool} (D:Swing (S.plank i j t 0) U r F w)
    (J:Swing (S.plank i j m 0) U s (-F) b)

def which (T:Swing A U r F w) (b:Bool):L4:=if b then T.hi else T.lo

omit [Fintype I] in
theorem walks:S.Walk i j D.step:=plank_delta D.high.1 D.low.1

omit [Fintype I] in
theorem compete (O:Orders (S.plank i j t 0) U r F) (P:Orders (S.plank i j m 0) U s (-F))
    (H:Stride (S.plank i j t 0) (D.which b) J.step)
    (K:Stride (S.plank i j m 0) (J.which w) D.step):False:=by
  have ha:=D.against J P
  have he:=J.against' D O
  have h₁: F J.step<0:=by simpa using J.inc' P
  have h₂:(-F) D.step<0:=neg_neg_of_pos (D.inc' O)
  cases w <;>cases b
  · have hx:=D.lo_add O (H.next D.low J.walks ha) h₁
    exact hx.not_ge (J.lo_add P (K.next J.low D.walks he) h₂).le
  · have hx:=D.hi_add O (H.next D.high J.walks ha) J.inc
    have hy:=J.lo_sub P (K.back J.low D.walks he) D.inc
    simp only [AddMonoidHom.neg_apply,neg_neg] at hy
    exact hx.not_ge hy.le
  · have hx:=D.lo_sub O (H.back D.low J.walks ha) J.inc
    have hy:=J.hi_add P (K.next J.high D.walks he) D.inc
    simp only [AddMonoidHom.neg_apply,neg_neg] at hy
    exact hx.not_ge hy.le
  have hx:=D.hi_sub O (H.back D.high J.walks ha) h₁
  exact hx.not_ge (J.hi_sub P (K.back J.high D.walks he) h₂).le

end Swing

end Oda.Concrete.Smooth

