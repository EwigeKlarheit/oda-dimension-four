import M172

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

namespace Wedge
variable [Fintype α] (L:S.Wedge z i B P Q p q a b c d) (A:S.Team z i B N T X)
    (R:S.Outside z i)
include L A R
theorem nonneg : 0≤d:=by
  obtain ⟨_,_,ha⟩:=L.locked A R
  have he:=L.link.det
  by_contra! hd
  have hn:b*c≤0:=by nlinarith
  rcases mul_nonpos_iff.mp hn with ⟨hb,hc⟩|⟨hb,hc⟩
  · obtain ⟨u,v⟩:=L.hp.negative
    have h₁: -p P.e≤p Q.e:=by
      rw[L.link.col₁]
      linarith only [mul_nonpos_of_nonneg_of_nonpos hb v.le,
        mul_nonpos_of_nonneg_of_nonpos (show 0≤a-1 by omega) u.le]
    have h₂: -p P.f≤p Q.f:=by
      rw[L.link.col₂]
      linarith only [mul_nonneg_of_nonpos_of_nonpos hc u.le,
        mul_nonneg_of_nonpos_of_nonpos (show d+1≤0 by omega) v.le]
    have :=L.pn A R (by omega);omega
  obtain ⟨u,v⟩:=L.hq.negative
  have h₁: -q Q.e≤q P.e:=by
    rw[L.link.inverse₁]
    linarith only [mul_nonneg_of_nonpos_of_nonpos hb v.le,
      mul_nonneg_of_nonpos_of_nonpos (show d+1≤0 by omega) u.le]
  have h₂: -q Q.f≤q P.f:=by
    rw[L.link.inverse₂]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hc u.le,
      mul_nonpos_of_nonneg_of_nonpos (show 0≤a-1 by omega) v.le]
  have :=L.qn A R (by omega);omega

theorem positive : 0<b ∧ 0<c:=by
  obtain ⟨hf,hg,ha⟩:=L.locked A R
  obtain ⟨u,v⟩:=L.hp.negative
  obtain ⟨w,y⟩:=L.hq.negative
  have hd:=L.nonneg A R
  have hn:0<b*c:=by linarith only [L.link.det,mul_nonneg ha.le hd]
  rcases mul_pos_iff.mp hn with h|⟨hb,hc⟩
  · exact h
  have he:0<q P.e:=by
    rw[L.link.col₁] at w
    by_contra! hz
    linarith only [w,mul_nonpos_of_nonneg_of_nonpos ha.le hz,mul_neg_of_neg_of_pos hb hf]
  have hh:0<p Q.f:=by
    rw[L.link.inverse₁ p] at u
    by_contra! hz
    linarith only [hz,u,mul_nonneg_of_nonpos_of_nonpos hb hz,mul_nonneg hd hg.le]
  have p₁:=L.pn A R hh.le
  have q₁:=L.qn A R he.le
  rw[L.link.col₁,L.link.col₂] at p₁ q₁
  have h:=L.direct
  unfold Direct at h
  have hp:0<1-b+d:=by omega
  linarith only [mul_lt_mul_of_pos_left p₁ he,
    mul_lt_mul_of_neg_left q₁ u,mul_lt_mul_of_pos_left h hp]
end Wedge

end Oda.Concrete.Smooth

