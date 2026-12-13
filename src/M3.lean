import M2

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

def tower (S:Smooth V I) (i:I) (N:α→L4 →+ ℤ) : R4 →ₗ[ℝ] ℝ × (α→ℝ) :=
  (S.normal i).prod (LinearMap.pi (fun a=>extend (N a)))

omit [Fintype I] in
theorem Aim.lock (H:S.Aim i N) {d:R4} (hi:S.normal i d=0)
    (hh:∀a,0≤extend (N a) d) : d=0:=by
  by_contra hd
  obtain ⟨a,ha⟩:=H d hd hi;exact ha.not_ge (hh a)

omit [Fintype I] in
theorem Aim.injective (H:S.Aim i N) : Function.Injective (S.tower i N):=by
  intro x y e;apply sub_eq_zero.mp
  exact H.lock (by rw [map_sub,sub_eq_zero];exact congrArg Prod.fst e)
    (fun a=>by rw [map_sub];exact sub_nonneg.mpr (congrFun (congrArg Prod.snd e) a).symm.le)

omit [Fintype I] in
theorem Aim.lower [Fintype α] (H:S.Aim i N) : 4≤Fintype.card α:=by
  classical
  have h:=LinearMap.finrank_le_finrank_of_injective H.injective
  simp [R4,Module.finrank_prod] at h
  by_contra! hn
  have hc:Fintype.card α=3:=by omega
  have hs:Function.Surjective (S.tower i N):=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [R4,Module.finrank_prod,hc])).mp H.injective
  obtain ⟨x,hx⟩:=hs (0,fun _=>1)
  have h₁(a):extend (N a) x=1:=congrFun (congrArg Prod.snd hx) a
  have h₂:=H.lock (congrArg Prod.fst hx) (fun a=>by rw [h₁];norm_num)
  obtain ⟨a⟩:=Fintype.card_pos_iff.mp (show 0<Fintype.card α by omega)
  simpa [h₂] using h₁ a

theorem Seal.total [Fintype α] (A:S.Seal z i B N T) (R:S.Outside z i) (c:Bool) :
    4≤Fintype.card {a//B a=c} ∧ Fintype.card {a//B a=c}+4≤Fintype.card α:=by
  have h₁:=(A.aim R c).lower
  have h₂:=(A.aim R (!c)).lower
  have eq:(fun a=>B a=(!c))=(fun a=>¬B a=c):=by
    ext a;cases c <;>cases B a <;>simp
  have he:Fintype.card {a//B a=(!c)}=Fintype.card {a//¬B a=c}:=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl α) (fun a=>iff_of_eq (congrFun eq a)))
  rw [he,Fintype.card_subtype_compl] at h₂
  exact ⟨h₁,by omega⟩

theorem Seal.lower [Fintype α] (A:S.Seal z i B N T) (R:S.Outside z i) :
    8≤Fintype.card α :=by
  have := A.total R true;omega

end Oda.Concrete.Smooth

