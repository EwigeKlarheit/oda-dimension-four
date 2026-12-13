import M197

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

namespace Tests39
theorem solve_linear (E:Finset L4) {D:Set L4} (hD:D.Finite)
    (hF:∀x∈D,0<F x) (he:∀x∈E,F x=0):
    ∃n:L4→+ℤ,(∀x∈D,0<n x) ∧ ∀x∈E,n x=0:=by
  classical
  induction E using Finset.induction_on generalizing D F with
  | empty=>
    obtain ⟨n,h⟩:=strict hD hF
    exact ⟨n,h,by simp⟩
  | @insert y E _ ih=>
    have e:∀x∈E,F x=0:=fun x hx=>he _ (Finset.mem_insert_of_mem hx)
    have f:F y=0:=he _ (Finset.mem_insert_self _ _)
    by_cases h:∃p:L4→+ℤ,0<p y ∧ ∀x∈E,p x=0
    · obtain ⟨p,hp,ep⟩:=h
      let v:=fun x:L4=>p y • x-p x • y
      have hh:∀x∈v '' D,0<F x:=by
        rintro _ ⟨x,hx,rfl⟩
        dsimp only [v]
        rw[map_sub,map_zsmul,map_zsmul,f,smul_zero,sub_zero,zsmul_eq_mul]
        exact mul_pos (Int.cast_pos.mpr hp) (hF _ hx)
      obtain ⟨n,hn,en⟩:=ih (hD.image v) hh e
      refine ⟨p y • n-n y • p,fun x hx=>?_,?_⟩
      · have l:=hn _ (Set.mem_image_of_mem v hx)
        unfold v at l
        rw[map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id] at l
        rw[AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,
          zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id,mul_comm (n y)];exact l
      intro x hx
      simp only [AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
      rcases Finset.mem_insert.mp hx with rfl|hx
      · ring
      rw[ep _ hx,en _ hx,mul_zero,mul_zero,sub_zero]
    obtain ⟨n,hn,en⟩:=ih hD hF e
    refine ⟨n,hn,fun x hx=>?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · by_contra ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact h ⟨-n,by simpa using neg_pos.mpr lt,fun x ex=>by simp [en _ ex]⟩
      exact h ⟨n,gt,en⟩
    exact en _ hx
end Tests39

end Oda.Concrete.Smooth

