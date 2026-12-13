import M237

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
namespace Curb
variable (L:Curb B P Q ξ)
include L

theorem high_low (x:L4) : t<n x ↔ m x≤s:=by
  rw[L.row,L.base,AddMonoidHom.neg_apply];omega

theorem low_high (x:L4) : n x≤t ↔ s<m x:=by
  rw[L.row,L.base,AddMonoidHom.neg_apply];omega

variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R

theorem rises (b:Bool): Rise (S.RingSites z i b) (asTone n) (t:ℝ):=by
  obtain ⟨x,hx,ex⟩:=A.level_top R L.D b
  obtain ⟨y,hy,ey⟩:=A.level_bot R L.D b
  exact ⟨finite_ring R.one b,⟨x,hx,Int.cast_lt.mpr ex⟩,y,hy,Int.cast_le.mpr ey⟩


end Curb

namespace Road
variable (L:S.Road i B P Q ξ p q u w a b c d)
include L
theorem turn [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i) (hd:d≠0):
    ∃F:Tone,S.Loud i F ∧ S.RingChange z i ξ n t F ∧ S.RingChange z i (!ξ) m s (-F)
      ∧ ∃a b l:ℝ,0<a ∧ 0<b ∧ ∀x,F x=a*q x - b*p x+l*n x:=by
  have h₁ : ∀x,Summit (S.RingSites z i ξ) (asTone (verge n q a c)) x →
      (t:ℝ)<asTone n x:=fun _ h=>Int.cast_lt.mpr (L.blue_end A R hd h)
  have h₂ : ∀x,Summit (S.RingSites z i (!ξ)) (-asTone (verge n q a c)) x →
      (t:ℝ)<asTone n x:=fun _ h=>Int.cast_lt.mpr (L.red_end A R hd h)
  have h₃ : ∀x,Summit (S.RingSites z i ξ) (-asTone (verge m p a b)) x →
      asTone n x≤(t:ℝ):=by
    intro x hx
    rw[asTone_at,Int.cast_le,L.L.low_high]
    apply L.mirror.red_end A R hd
    rwa[Bool.not_not]
  have h₄ : ∀x,Summit (S.RingSites z i (!ξ)) (- -asTone (verge m p a b)) x →
      asTone n x≤(t:ℝ):=by
    intro x hx
    rw[neg_neg] at hx
    rw[asTone_at,Int.cast_le,L.L.low_high]
    exact L.mirror.blue_end A R hd hx
  obtain ⟨j,hj,l,H,K⟩:=braid_turns (L.L.rises A R ξ) (L.L.rises A R (!ξ)) h₁ h₂ h₃ h₄
  let F:=tip (braid (asTone (verge n q a c)) (-asTone (verge m p a b)) j) (asTone n) l
  have e(x:L4): F x=2*(1-j)*q x-2*j*p x+(l-(1-j)*minTilt a c-j*minTilt a b)*n x:=by
    unfold F;rw[tip_at,braid_at,AddMonoidHom.neg_apply,asTone_at,asTone_at,
      asTone_at,verge_at,verge_at,show m x= -n x by rw[L.L.row,AddMonoidHom.neg_apply]]
    push_cast;ring
  refine ⟨F,⟨P.e,L.bot.re,?_⟩,H,?_,2*(1-j),2*j,l-(1-j)*minTilt a c-j*minTilt a b,
    mul_pos (by norm_num) (sub_pos.mpr hj.2),mul_pos (by norm_num) hj.1,e⟩
  · rw[e,L.bot.ne,L.bot.we,L.xe,Int.cast_zero, mul_zero,mul_zero,add_zero,zero_sub]
    exact neg_ne_zero.mpr (mul_pos (mul_pos (by norm_num) hj.1) (Int.cast_pos.mpr L.pos)).ne'
  obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩:=K
  exact ⟨⟨y,hy,Int.cast_lt.mpr ((L.L.low_high _).mp (Int.cast_le.mp ey))⟩,
    x,hx,Int.cast_le.mpr ((L.L.high_low _).mp (Int.cast_lt.mp ex))⟩
end Road

end Oda.Concrete.Smooth

