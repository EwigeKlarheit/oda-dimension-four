import M249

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
namespace Road
variable (L:S.Road i B P Q ξ p q u w a b c d)
include L

omit [Fintype I]
theorem across (H:S.March z i ξ n t F x y) (k:ℝ):
    dial Q y x q k=dial P x y q (1-k):=by
  rw[dial,dial,reach_reverse L.L.row L.L.base (H.e.trans_lt H.f),L.toLines.path.2]

theorem crosses (H:S.March z i ξ n t F x y) (k:ℝ):
    dial Q y x p k=dial P x y p (1-k):=by
  rw[dial,dial,reach_reverse L.L.row L.L.base (H.e.trans_lt H.f),L.toLines.path.1]

theorem upper_corner (H:S.March z i ξ n t F x y)
    (A:S.Team z i B N T X) (hc:c= -1)
    (hp:dial P x y p 1≤0) (hq:dial P x y q 1≤0): False:=by
  have D:=H.rev L.L.row L.L.base
  rw[←show dial Q y x p 0=dial P x y p 1 by simpa using L.crosses H 0] at hp
  rw[←show dial Q y x q 0=dial P x y q 1 by simpa using L.across H 0] at hq
  have h:=D.frame A L.top q 0
  rw[L.ye,L.yf,hc,Int.cast_neg,Int.cast_one,mul_zero,add_zero] at h
  apply D.corner A L.top (by rw[L.L.high.1,Bool.not_not]) hp
  apply nonpos_of_mul_nonpos_right _ (Int.cast_pos.mpr L.pos : (0:ℝ)<a)
  linarith only [h,hp,hq]

theorem ramp (A:S.Team z i B N T X) (ha:a=1) (hb:b=1)
    (hx:S.Zone z i ξ (embed x)) (he:n x≤t) (hy:0<q x-q (X P.a)):
    q x-q (X P.a)+(t-n x)+1≤p x-p (X P.a):=by
  have h:=(L.window A hx (sub_nonneg.mpr he) (by omega)).f₁
  rw[ha,hb,mul_one] at h
  have g:=(h.middle A (by omega)).1
  have e:=L.toLines.top_slide (site_plane (P:=P) A hx)
  rw[L.xe,L.xf,ha,hb,map_sub,map_sub,map_sub,mul_one,mul_one] at e
  omega

end Road

end Oda.Concrete.Smooth

