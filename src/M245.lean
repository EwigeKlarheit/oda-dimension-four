import M244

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

theorem hinge (A:S.Team z i B N T X) {g:L4} (M:S.Triad i n P.e P.f g u q)
    (hc:B P.c=ξ) (hd:B P.d=ξ) (hy:1≤dial P x y q 0):
    0<dial P x y u 0 ∧ dial P x y u 0<1:=by
  obtain ⟨h₁,h₂,h₃,h₄⟩:=A.side P
  constructor
  · have e:=H.strict A P _ hc (r:=0) le_rfl zero_le_one
    rw[H.frame A M,←Int.cast_sub,←map_sub,←show P.f=X P.c-X P.a from rfl] at e
    by_contra! hn
    linarith only [e,mul_nonneg_of_nonpos_of_nonpos
      (show (N P.c P.e:ℝ)≤0 by exact_mod_cast h₁.le) hn,
      mul_le_mul_of_nonneg_left hy (Int.cast_nonneg h₂.le : (0:ℝ)≤N P.c P.f)]
  have e:=H.strict A P _ hd (r:=0) le_rfl zero_le_one
  rw[H.frame A M,P.d_eq,map_add,map_add] at e;push_cast at e
  by_contra! hn
  linarith only [e,mul_le_mul_of_nonneg_left hn (Int.cast_nonneg h₃.le : (0:ℝ)≤N P.d P.e),
    mul_le_mul_of_nonneg_left hy (Int.cast_nonneg h₄.le : (0:ℝ)≤N P.d P.f)]

theorem corner (A:S.Team z i B N T X) {g:L4} (M:S.Triad i n P.e P.f g u q)
    (ha:B P.a=ξ) (hy:dial P x y q 0≤0) (hu:dial P x y u 0≤0):False:=by
  have e:=H.strict A P _ ha (r:=0) le_rfl zero_le_one
  rw[H.frame A M,sub_self,mul_zero,add_zero] at e
  have h₁:N P.a P.e≤0:=by rw[Pane.e,map_sub];exact sub_nonpos.mpr (A.below P.block.ab.symm).le
  have h₂:N P.a P.f≤0:=by rw[Pane.f,map_sub];exact sub_nonpos.mpr (A.below P.block.ac.symm).le
  exact e.not_ge (add_nonneg (mul_nonneg_of_nonpos_of_nonpos (Int.cast_nonpos.mpr h₁) hu)
    (mul_nonneg_of_nonpos_of_nonpos (Int.cast_nonpos.mpr h₂) hy))

theorem ray {h k:ℝ} (H₁:∀x,F x=h*(q x-ρ*p x)+k*n x) (P:Pane X n t):
    reachAt n t x y F 0-F (X P.a)=h*(dial P x y q 0-ρ*dial P x y p 0):=by
  have g:=H.wid.ne'
  simp only [dial,reachAt,drift_eq,asTone_at,H₁,P.block.one]
  field_simp;ring
end March

end Oda.Concrete.Smooth

