import M181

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

theorem sharp_upper (hx:S.Zone z i ξ (embed x)) (he:t<n x):
    w x-w (X P.a)≤n x-t-1:=by
  have h:=L.reflect.sharp_lower A R (x:=x) (by rw[Bool.not_not];exact hx) ((L.board.high_low _).mp he)
  replace h : w x-w (X Q.a)≤s-m x:=h.1
  rw[L.wg,L.board.row,L.board.base,AddMonoidHom.neg_apply] at h
  omega

theorem narrow_upper (hx:S.Zone z i ξ (embed x)) (he:t<n x) (ha:a=1)
    (hw:0<w x-w (X P.a)):
    w x-w (X P.a)-b*(u x-u (X P.a))≤n x-t-1:=by
  let k:=n x-t
  have hk:0<k:=sub_pos.mpr he
  obtain ⟨r,l,y,v,E,hy,hv⟩:=L.board.round A R hk hx (by unfold k;omega)
  have e:=congrArg u E.eq
  have f:=congrArg w E.eq
  have we :w Q.e=0:=L.reflect.uf
  have wf :w Q.f=1:=L.reflect.ue
  have ue :u Q.e= -a:=L.reflect.wf
  have uf :u Q.f=c:=L.reflect.we
  simp only [map_add,map_zsmul] at e f
  simp only [zsmul_eq_mul,Int.cast_id,L.ug,L.ue,L.uf,ue,uf,ha] at e
  simp only [zsmul_eq_mul,Int.cast_id,L.wg,L.we,L.wf,we,wf,ha] at f
  have ev:v=0:=by
    by_contra hn
    linarith only [mul_le_mul_of_nonneg_left (by omega : v≤ -1) hk.le,
      hw,f,E.two.2,mul_nonneg L.hb.le E.one.1]
  rw[ev] at e f
  change _≤k-1
  linarith only [f,congrArg (b*·) e,E.two.2,mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg L.hb.le hk.le) hy]
end Lane

end Oda.Concrete.Smooth

