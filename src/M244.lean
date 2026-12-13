import M243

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

namespace March
variable (H:S.March z i ξ n t F x y)
include H
omit [Fintype I]
theorem frame (A:S.Team z i B N T X) {g:L4} (M:S.Triad i n P.e P.f g u q)
    (f:L4→+ℤ) (r:ℝ):
    dial P x y f r=f P.e*dial P x y u r+f P.f*dial P x y q r+f g*r:=by
  have aux(v:L4)(hv:S.Zone z i ξ (embed v)):
      ((f v:ℝ)-f (X P.a))=f P.e*((u v:ℝ)-u (X P.a))+f P.f*((q v:ℝ)-q (X P.a))+
      f g*((n v:ℝ)-t):=by
    have e:=congrArg f (M.expand (v-X P.a) (Road.site_plane A hv))
    simp only [map_add,map_zsmul,map_sub,P.block.one] at e
    simp only [zsmul_eq_mul,Int.cast_id] at e
    rw [mul_comm,mul_comm (f P.f:ℝ),mul_comm (f g:ℝ)];exact_mod_cast e
  have a:=aux x H.lo.1
  have b:=aux y H.hi.1
  have h:=H.wid.ne'
  simp only [dial_at,drift_eq,asTone_at];field_simp
  linarith only [congrArg ((n y-t-r:ℝ)*·) a,congrArg ((t+r-(n x:ℝ))*·) b]

theorem strict (A:S.Team z i B N T X) (P:Pane X n t) (l:α) (hl:B l=ξ) (hr:0≤r) (hk:r≤1):
    dial P x y (N l) r<N l (X l)-(N l (X P.a):ℝ):=by
  apply sub_lt_sub_right
  apply lt_of_le_of_lt (H.between (asTone (N l)) hr hk).2
  rw[(A.hit l).eq]
  exact max_lt (Int.cast_lt.mpr ((A.valid _).site (by rw[hl];exact H.lo.1)))
    (Int.cast_lt.mpr ((A.valid _).site (by rw[hl];exact H.hi.1)))
end March

end Oda.Concrete.Smooth

