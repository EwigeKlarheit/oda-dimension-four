import M180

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
namespace Lane
variable (L:S.Lane z i B P Q ξ p q a b c d u w)
include L
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R

omit [Fintype I] [Fintype α] A R in
theorem steep : b*(-p P.f)<p Q.e ∧ 0< -p P.f ∧ p Q.f<0:=by
  obtain ⟨e,f⟩:=L.hp.negative
  rw[L.link.col₁,L.link.col₂]
  exact ⟨by linarith only [mul_neg_of_pos_of_neg L.ha e],
    neg_pos.mpr f,add_neg (mul_neg_of_pos_of_neg L.hc e) (mul_neg_of_pos_of_neg L.hd f)⟩

omit [Fintype I] [Fintype α] A R in
theorem sum : sumPos Q p=p Q.e:=by
  obtain ⟨e,f,g⟩:=L.steep
  unfold sumPos
  rw[max_eq_right ((mul_pos L.hb f).trans e).le,max_eq_left g.le,add_zero]

theorem pressure (hx:S.Zone z i ξ (embed x)) (he:n x≤t):
    (-p P.f)*(w x-w (X P.a))<p Q.e*(u x-u (X P.a)+a*(n x-t)):=by
  have e:=L.board.lower_sign L.hp hx he
  rw[guide_at,guide_at,P.block.one,L.sum] at e
  obtain ⟨v,hv,H⟩:=L.at_site A R hx
  have l:=H p
  rw[L.link.col₁] at e
  rw[hv,L.link.col₁]
  linarith only [mul_lt_mul_of_pos_left e L.ha,congrArg (a*·) l]
end Lane

end Oda.Concrete.Smooth

