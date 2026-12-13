import M12

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

omit [Fintype I] in
theorem Aim.bounded [Fintype α] (H:S.Aim i N) (T:α→ℤ):
    {x:L4|S.sl i x=0 ∧ ∀a,N a x≤T a}.Finite:=by
  let F:={x:L4|S.sl i x=0 ∧ ∀a,N a x≤T a}
  by_contra h
  have hi:F.Infinite:=h
  let A:=hi.natEmbedding F
  let f:=fun m:ℕ=>fun a:α=>(T a-N a (A m).val).toNat
  obtain ⟨m,l,hm,hle⟩:=wellQuasiOrdered_le f
  have h₁:S.normal i (embed ((A m).val-(A l).val))=0:=by
    have h₂:S.sl i (A m).val=0:=(A m).property.1
    have h₃:S.sl i (A l).val=0:=(A l).property.1
    rw [normal,extend_at,map_sub]
    unfold sl at h₂ h₃
    simp [show S.row i (A m).val=S.row i (A l).val by omega]
  have h₂:=H.lock h₁ (fun a=>by
    rw [extend_at,map_sub]
    have h₀:N a (A m).val≤T a:=(A m).property.2 a
    have h₁:N a (A l).val≤T a:=(A l).property.2 a
    have he:(T a-N a (A m).val).toNat≤(T a-N a (A l).val).toNat:=hle a
    exact_mod_cast (show 0≤N a (A m).val-N a (A l).val by omega))
  have h₃:(A m).val=(A l).val:=sub_eq_zero.mp (Oda.Assembly.embed_inj (h₂.trans (map_zero embed).symm))
  exact hm.ne (A.injective (Subtype.ext h₃))

theorem Seal.finite_fit [Fintype α] (A:S.Seal z i B N T) (R:S.Outside z i) (a:α):
    {x|S.Fit i N T a x}.Finite:=by
  refine ((A.aim R (!B a)).bounded (fun l=>T l.val)).subset ?_
  intro x hx
  refine ⟨hx.1,fun b=>(hx.2 b.val ?_).le⟩
  intro h
  have :=b.property
  rw [h] at this;cases B a <;>simp_all

end Oda.Concrete.Smooth

