import M79

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

def braid (Q F:Tone) (t:ℝ):Tone:=(1-t) • Q+t • F

theorem braid_at (Q F:Tone) (t:ℝ) (x:L4):braid Q F t x=(1-t)*Q x+t*F x:=rfl

theorem braid_zero (Q F:Tone):braid Q F 0=Q:=by simp[braid]
theorem braid_one (Q F:Tone):braid Q F 1=F:=by simp[braid]

theorem braid_continuous (Q F:Tone) (x:L4): Continuous fun t:ℝ=>braid Q F t x:=
  ((continuous_const.sub continuous_id').mul continuous_const).add (continuous_id'.mul continuous_const)

theorem intersect (HA:Rise A U r) (HE:Rise E U s)
    (h₀:HA.slope V₁≤HE.slope V₁) (h₁:HE.slope V₂≤HA.slope V₂):
    ∃t∈Set.Icc (0:ℝ) 1, ∃l:ℝ, Turns A U r (tip (braid V₁ V₂ t) U l) ∧
      Turns E U s (tip (braid V₁ V₂ t) U l):=by
  have hc:Continuous (fun t:ℝ=>HA.slope (braid V₁ V₂ t)-HE.slope (braid V₁ V₂ t)):=
    (HA.continuous (braid_continuous V₁ V₂)).sub (HE.continuous (braid_continuous V₁ V₂))
  obtain ⟨t,ht,he⟩:=intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0:ℝ)∈Set.Icc (HA.slope (braid V₁ V₂ 0)-HE.slope (braid V₁ V₂ 0))
        (HA.slope (braid V₁ V₂ 1)-HE.slope (braid V₁ V₂ 1)) by
      rw[braid_zero,braid_one];exact ⟨sub_nonpos.mpr h₀,sub_nonneg.mpr h₁⟩)
  refine ⟨t,ht,_,HA.cross _,?_⟩
  rw [sub_eq_zero.mp he];exact HE.cross _

end Oda.Concrete.Smooth

