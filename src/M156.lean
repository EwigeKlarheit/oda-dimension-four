import M155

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

theorem cap_one {a b l:ℤ} (hl:0≤l∧l<b): -l*a≤(b-1)*max 0 (-a):=by
  rw[neg_mul,←mul_neg]
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 (-a)) hl.1).trans
    (mul_le_mul_of_nonneg_right (by omega) (le_max_left _ _))

namespace Stack
variable [Fintype α] (L:Stack B P Q c) (A:S.Team z i B N T X) (R:S.Outside z i)
include L A R
theorem upper (hx:S.Zone z i c (embed x)) (he:n x=t+k) (hk:0<k)
    (hf:0≤p Q.e) (hg:0≤p Q.f):
    p x-p (X P.a)≤k*(p (X Q.a)-p (X P.a))+(k-1)*sumPos P (-p):=by
  obtain ⟨r,l,u,w,E,hu,hw⟩:=L.round A R hk hx he
  have hh:=congrArg p E.eq
  simp only [map_add,map_zsmul] at hh
  simp only [zsmul_eq_mul,Int.cast_id] at hh
  have he₁:=mul_nonpos_of_nonneg_of_nonpos hk.le (mul_nonpos_of_nonpos_of_nonneg hu hf)
  have he₂:=mul_nonpos_of_nonneg_of_nonpos hk.le (mul_nonpos_of_nonpos_of_nonneg hw hg)
  unfold sumPos
  simp only [AddMonoidHom.neg_apply]
  linarith only [hh,he₁,he₂,cap_one (a:=p P.e) E.one,cap_one (a:=p P.f) E.two]

theorem other_sign (H:S.Spear z i c X P.a p)
    (hx:S.Zone z i (!c) (embed x)) (he:n x≤t):guide P Q p (X P.a)≤guide P Q p x:=by
  have hr:m x=s+(t+1-n x):=by rw[L.row,L.base,AddMonoidHom.neg_apply];omega
  obtain ⟨a,b⟩:=H.negative
  have hh:=L.mirror.upper A R hx hr (by omega) (p:=-p)
    (by rw[AddMonoidHom.neg_apply];omega) (by rw[AddMonoidHom.neg_apply];omega)
  simp only [AddMonoidHom.neg_apply,neg_neg] at hh
  rw[guide_at,guide_at,P.block.one]
  linarith only [hh]

theorem imbalance (H:S.Spear z i c X P.a p) (hf:0≤p Q.e) (hg:0≤p Q.f):
    sumPos Q p<sumPos P (-p):=by
  obtain ⟨x,hx,hn,e⟩:=L.rise_site A R H
  have hh:=L.upper A R hx (show n x=t+(n x-t) by omega) (by omega) hf hg
  rw[guide_at,guide_at,P.block.one] at e
  have h:(n x-t)*sumPos Q p≤(n x-t-1)*sumPos P (-p):=by linarith
  have pos:0<sumPos P (-p):=by
    obtain ⟨a,b⟩:=H.negative;unfold sumPos;simp only [AddMonoidHom.neg_apply];omega
  by_contra! hn'
  linarith only [pos,h,mul_le_mul_of_nonneg_left hn' (show 0≤n x-t by omega)]
end Stack

end Oda.Concrete.Smooth

