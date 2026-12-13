import M248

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
variable (C:S.Course z i ξ n m t s F x₀ x₁ y₀ y₁ p q ρ)
include C

variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i) (hd:d≠0)
include A R hd

theorem gate (h:(upper a c:ℝ)<dial Q y₀ y₁ q 0):
    0<c ∧ (c:ℝ)≤ρ ∧ 0<dial Q y₀ y₁ p 0 ∧ dial P x₀ x₁ p 0≤upper a b:=by
  obtain ⟨hc,g,hp⟩:=L.mirror.large C.mirror A R h
  have hc': (c:ℝ)≤ρ:=by simpa using (inv_mul_le_iff₀ C.rpos).mp g
  refine ⟨hc,hc',hp,?_⟩
  by_contra! he
  obtain ⟨hb,u,_⟩:=L.large C A R he
  have e:b*c≤1:=by
    have f:= (mul_le_mul_of_nonneg_right hc' (Int.cast_nonneg hb.le : (0:ℝ)≤b)).trans u
    rw[mul_comm (c:ℝ)] at f;exact_mod_cast f
  have eq:b*c=1:=by have :=mul_pos hb hc;omega
  have :=mul_ne_zero L.pos.ne' hd;have :=L.det;omega

theorem narrow (h:(upper a c:ℝ)<dial Q y₀ y₁ q 0):
    a=1 ∧ (b=1 ∨ b= -1) ∧ 2*dial Q y₀ y₁ p 0≤1 ∧
    (1:ℝ)-2*upper a b≤2*drift n x₀ x₁ (asTone p):=by
  obtain ⟨_,_,hp,he⟩:=L.gate C A R hd h
  have g:2*dial Q y₀ y₁ p 0≤lipFlag a b:=le_of_not_gt fun hn=>
    he.not_gt (L.mirror.vault C.mirror A hd hn)
  have f:upper a b=lower a b:=by
    by_contra! hn
    rw[show lipFlag a b=0 from if_neg hn,Int.cast_zero] at g;linarith
  have eg:lipFlag a b=1:=if_pos f
  rw[eg,Int.cast_one] at g
  obtain ⟨ha,hb⟩:=narrow_height L.pos (by rw[mul_comm c];exact L.det : c*b-a*d=1) f
  refine ⟨ha,hb,g,?_⟩
  have t₀:(maxTilt a b:ℝ)=2*upper a b-1:=by unfold maxTilt;rw[eg];push_cast;ring
  by_contra! hn
  apply he.not_gt
  apply L.mirror.land C.mirror A hd
  linarith only [t₀,hn]

end Road

end Oda.Concrete.Smooth

