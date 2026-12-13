import M274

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
variable (L:S.Road i B P Q ξ p q u w a 1 1 0)
include L

theorem pole [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i):
    ∃F:Tone,∃r:ℝ,(∀x,F x= -((n+u) x:ℝ)-r*n x)∧
      S.RingChange z i ξ n t F ∧ S.RingChange z i (!ξ) n t (-F):=by
  let H:=L.L.rises A R ξ
  let K:=L.L.rises A R (!ξ)
  obtain ⟨b,hb,F,hf,f⟩:=L.north A R H K
  obtain ⟨c,hc,G,hg,g⟩:=L.align.south A R H K
  obtain ⟨j,hj,l,M,E⟩:=RingChange.crossing H K f g
  let Z:=tip (braid F G j) (asTone n) l
  let h:ℝ:=(1-j)*b+j*(c+a)
  let d:ℝ:=1-2*j
  have h₁:0≤h:=add_nonneg (mul_nonneg (sub_nonneg.mpr hj.2) hb)
    (mul_nonneg hj.1 (add_nonneg hc (Int.cast_nonneg L.pos.le)))
  have h₂:0≤h+d*a:=by
    unfold h d
    linarith only [mul_nonneg (sub_nonneg.mpr hj.2) (add_nonneg hb (Int.cast_nonneg L.pos.le)),
     mul_nonneg hj.1 hc]
  have e(x:L4):Z x=d*q x-h*(n+u) x-(-l-j*a)*n x:=by
    unfold Z d h
    rw[tip_at,asTone_at,braid_at,hf,hg,L.L.row]
    simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,AddMonoidHom.neg_apply,zsmul_eq_mul,Int.cast_id]
    push_cast;ring
  rcases lt_trichotomy d 0 with a₁|a₁|a₁
  · exact False.elim (L.negative_half A R a₁ h₂ e M E)
  · have hh:0<h:=by
      have hp:0<j:=by unfold d at a₁;linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hj.2) hb)
        (mul_pos hp (add_pos_of_nonneg_of_pos hc (Int.cast_pos.mpr L.pos)))
    refine ⟨h⁻¹ • Z,(-l-j*a)/h,fun x=>?_,M.enlarge (inv_pos.mpr hh) (fun _=>rfl),
      E.enlarge (inv_pos.mpr hh) (by intro x;rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,
        AddMonoidHom.smul_apply,smul_eq_mul,mul_neg])⟩
    rw[AddMonoidHom.smul_apply,smul_eq_mul,e,a₁]
    have :=hh.ne';field_simp;ring
  exact False.elim (L.positive_half A R a₁ h₁ e M E)

end Road

end Oda.Concrete.Smooth

