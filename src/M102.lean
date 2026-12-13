import M90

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

theorem disk_turns {W:Tone}
    (HA:Rise A U r) (HE:Rise E W s)
    (h₀:∀x,Summit E (-(tip V₁ U (HA.slope V₁))) x → s < W x)
    (h₁:∀x,Summit E (-(tip V₂ U (HA.slope V₂))) x → W x ≤ s) :
    ∃t∈Set.Ioo (0:ℝ) 1,∃l,Turns A U r (tip (braid V₁ V₂ t) U l) ∧
      Turns E W s (-(tip (braid V₁ V₂ t) U l)):=by
  let f:=fun t:ℝ=> -(tip (braid V₁ V₂ t) U (HA.slope (braid V₁ V₂ t)))
  have hc:=HA.continuous (braid_continuous V₁ V₂)
  have h:Continuous (fun t=>HE.slope (f t)):=HE.continuous fun x=>
    ((braid_continuous V₁ V₂ x).add (hc.mul continuous_const)).neg
  have hl:HE.slope (f 0)<0:=by
    refine HE.lower ?_
    rw [tip_zero];simp only [f,braid_zero];exact h₀
  have hr:0<HE.slope (f 1):=by
    refine HE.upper ?_
    rw [tip_zero];simp only [f,braid_one];exact h₁
  obtain ⟨t,ht,he⟩:=intermediate_value_Icc zero_le_one h.continuousOn
    (show (0:ℝ) ∈Set.Icc (HE.slope (f 0)) (HE.slope (f 1)) from ⟨hl.le,hr.le⟩)
  have hs:=HE.cross (f t)
  change HE.slope (f t)=0 at he
  rw [he,tip_zero] at hs
  exact ⟨t,⟨ht.1.lt_of_ne (by rintro rfl;exact hl.ne he),
    ht.2.lt_of_ne (by rintro rfl;exact hr.ne he.symm)⟩,_,HA.cross _,hs⟩

end Oda.Concrete.Smooth

