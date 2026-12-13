import M162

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

variable {F G W H:Tone}

theorem cap_real {a:ℝ} {b l:ℤ} (hl:0≤l∧l<b): (l:ℝ)*a≤(b-1:ℝ)*max 0 a:=by
  have e₁:0≤(l:ℝ):=by exact_mod_cast hl.1
  have e₂:(l:ℝ)≤b-1:=by exact_mod_cast (show l≤b-1 by omega)
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 a) e₁).trans
    (mul_le_mul_of_nonneg_right e₂ (le_max_left _ _))

namespace Stack
variable [Fintype α] (L:Stack B P Q c) (A:S.Team z i B N T X) (R:S.Outside z i)
include L A R

theorem back (hx:S.Zone z i (!c) (embed x)) (he:s<m x) (H:∀a,F (X a)≤F (X P.a)):
    F (X P.a)≤F x:=by
  let k:=m x-s
  have hk:0<k:=by unfold k;omega
  obtain ⟨r,l,u,w,E,hu,hw⟩:=L.mirror.round A R hk hx (by unfold k;omega)
  have hh:=congrArg F E.eq
  simp only [map_add,map_zsmul] at hh
  simp only [zsmul_eq_mul,Int.cast_sub,Int.cast_one] at hh
  have hv:=Q.cover F H
  unfold cap at hv
  have hp:F P.e≤0:=by rw[Pane.e,map_sub];exact sub_nonpos.mpr (H _)
  have hq:F P.f≤0:=by rw[Pane.f,map_sub];exact sub_nonpos.mpr (H _)
  have hr:0<(k:ℝ):=Int.cast_pos.mpr hk
  have hl:0≤(k:ℝ)-1:=sub_nonneg.mpr (by exact_mod_cast hk)
  have he₁:=mul_nonneg hr.le (mul_nonneg_of_nonpos_of_nonpos (Int.cast_nonpos.mpr hu) hp)
  have he₂:=mul_nonneg hr.le (mul_nonneg_of_nonpos_of_nonpos (Int.cast_nonpos.mpr hw) hq)
  linarith only [hh,he₁,he₂,cap_real (a:=F Q.e) E.one,cap_real (a:=F Q.f) E.two,
    mul_le_mul_of_nonneg_left hv hl]

theorem beyond (K:S.RingChange z i c n t F) (M:S.RingChange z i (!c) m s (-F))
    (hf:S.Loud i F) (hx:Summit (S.RingSites z i c) F x):F (X P.a)<F x:=by
  by_contra! h
  have H(a:α):F (X a)≤F (X P.a):=by
    by_contra! he
    exact h.not_gt (A.tone_reach R he (by rw[L.low.1];exact hx))
  obtain ⟨⟨y,hy,ey⟩,_⟩:=M
  have he:=L.back A R hy.1 (Int.cast_lt.mp ey) H
  have h₁:F P.e≤0:=by rw[Pane.e,map_sub];exact sub_nonpos.mpr (H _)
  have h₂:F P.f≤0:=by rw[Pane.f,map_sub];exact sub_nonpos.mpr (H _)
  have aux(l:α)(hl:B l= !c)(hh:F (X P.d)<F (X l)):False:=by
    have hq:=A.tone_reach R (F:=-F) (a:=l) (b:=P.d)
      (by rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply];exact neg_lt_neg hh)
      (x:=y) (by rw[hl];exact hy)
    rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_lt_neg_iff] at hq
    exact hq.not_ge ((H l).trans he)
  rcases RingChange.horizontal K A R L.D P hf with g|g
  · exact aux P.c L.low.2.2.1 (by rw[P.d_eq,map_add,map_add,Pane.f,map_sub];linarith only [lt_of_le_of_ne h₁ g])
  exact aux P.b L.low.2.1 (by rw[P.d_eq,map_add,map_add,Pane.e,map_sub];linarith only [lt_of_le_of_ne h₂ g])

end Stack

end Oda.Concrete.Smooth

