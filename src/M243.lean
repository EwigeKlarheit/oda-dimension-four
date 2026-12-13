import M242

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

theorem course [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i) (hd:d≠0) (hξ:ξ=false):
    ∃F x₀ x₁ y₀ y₁ ρ,S.Course z i ξ n m t s F x₀ x₁ y₀ y₁ p q ρ:=by
  subst ξ
  obtain ⟨F,hf,K,M,h,g,l,hh,hg,H⟩:=L.turn A R hd
  obtain ⟨x₀,x₁,y₀,y₁,J,e⟩:=RingChange.join_step L.L.row R K M hf (-asTone p)
  change 0≤drift n x₀ x₁ (-asTone p)+drift m y₀ y₁ (-asTone p) at e
  rw[drift_neg,drift_neg] at e
  refine ⟨F,x₀,x₁,y₀,y₁,g/h,J,L.L.row,L.L.base,hf,K,M,div_pos hg hh,⟨h,l,hh,?_⟩,by linarith,?_⟩
  · intro x;rw[H];have :=hh.ne';field_simp
  have v₁:drift n x₀ x₁ F=h*drift n x₀ x₁ (asTone q)-g*drift n x₀ x₁ (asTone p)+l:=by
    have :=J.left.wid.ne';simp only [drift_eq,H,asTone_at];field_simp;ring
  have v₂:drift m y₀ y₁ F=h*drift m y₀ y₁ (asTone q)-g*drift m y₀ y₁ (asTone p)-l:=by
    have :=J.right.wid.ne'
    have u(x:L4):n x= -m x:=by simp[L.L.row]
    simp only [drift_eq,H,asTone_at,u,Int.cast_neg];field_simp;ring
  apply nonpos_of_mul_nonpos_right _ hh
  linarith only [v₁,v₂,J.drift_cancel L.L.row,mul_nonneg hg.le e]

end Road

end Oda.Concrete.Smooth

