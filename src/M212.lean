import M211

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
namespace Lane
variable (L:S.Lane z i B P Q ξ p q a b c d u w)
include L
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R
variable (J:Glint p q n F) (K:S.RingChange z i ξ n t F)
    (M:S.RingChange z i (!ξ) m s (-F)) (hf:S.Loud i F)
    (C:S.JoinStep z i ξ n m t s F x₀ x₁ y₀ y₁)
    (e:0≤drift n x₀ x₁ (asTone u)+drift m y₀ y₁ (asTone u))
    (g:F Q.f≤0)
include J K M hf C e g

theorem positive_side : 0<N P.b Q.e:=by
  have he : (0:ℝ)< -(N P.b P.f:ℝ):=by exact_mod_cast neg_pos.mpr (A.spear L.board.low.2.1).test_b.2
  obtain ⟨i,j⟩:=L.lead A R J K M hf C e g
  have k:=(L.bottom_pair A R J K M hf C e g).2.2
  exact Int.cast_pos.mp (pos_of_mul_pos_left ((mul_pos he (sub_pos.mpr i)).trans k)
    (sub_nonneg.mpr j.le))

theorem forward_site : N P.b (X P.a)<N P.b (X Q.a):=by
  obtain ⟨h₀,h₁⟩:=L.high_side A R J K M hf C e g
  have hp:=L.positive_side A R J K M hf C e g
  obtain ⟨e₀,e₁⟩:=(A.spear L.board.low.2.1).test_b
  have ht: -(N P.b P.f)*(w y₁-w (X P.a))-N P.b Q.e*(u y₁-u (X P.a)) ≥ a*N P.b P.e:=by
    by_cases h:0<u y₁-u (X P.a)
    · have hb:=(L.sharp_lower A R C.right.hi.1 h₀).2 h
      rw[L.link.col₁]
      linarith only [mul_le_mul_of_nonpos_left hb e₁.le,
        mul_le_mul_of_nonneg_left (show 1≤u y₁-u (X P.a) by omega) (mul_pos L.ha e₀).le]
    have f:=L.link.col₁ (N P.b)
    linarith only [f,mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.mp h),hp,
      mul_lt_mul_of_neg_left h₁ e₁]
  have hs:=(A.spear L.board.low.2.1).site _ C.right.hi.1
  obtain ⟨v,hv,H⟩:=L.at_site A R C.right.hi.1
  have hq:=H (N P.b)
  have q:N P.b (X P.b)-N P.b (X P.a)=N P.b P.e:=(map_sub _ _ _).symm
  rw[hv,L.link.col₁] at ht
  by_contra! hn
  linarith only [ht,congrArg (a*·) hq,congrArg (a*·) q,mul_lt_mul_of_pos_left hs L.ha,
    mul_nonneg L.ha.le (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hn) (sub_nonpos.mpr h₀))]

theorem behind : N P.b Q.e<N P.b P.e:=by
  have hk:=L.forward_site A R J K M hf C e g
  have hn:P.b≠Q.b:=by
    intro h
    have e:=P.block.two
    rw[h] at e
    have f:=Q.block.two
    have v:=congrArg (fun r:L4→+ℤ=>r (X Q.b)) L.board.row
    change m (X Q.b)=(-n) (X Q.b) at v
    rw[AddMonoidHom.neg_apply,e] at v
    have :=L.board.base;omega
  have h:=(A.spear L.board.low.2.1).rest _ hn.symm
  rw[Pane.e,Pane.e,map_sub,map_sub];omega
end Lane

end Oda.Concrete.Smooth

