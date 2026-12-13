import Smooth

/-! Rank-three coordinates for an arbitrary primitive normal,
without any shortest-row or metric conditions. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling.Realization

variable {M X : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]
  {G : Metric M} {A : Realization G X}

structure Section (A : Realization G X) where
  p : M →+ ℤ
  b : K4 ≃+ M
  hb : ∀ x, p (b x) = x.2

theorem section_of_unit (A : Realization G X) (B : K4 ≃+ M) {p : M →+ ℤ}
    {u : M} (hu : p u = -1) : ∃ D : A.Section, D.p = p := by
  obtain ⟨b,d,hd,hb⟩ := reduce4 p B u (by omega)
  have hh : d ∣ (-1:ℤ) := ⟨(b.symm u).2,by simpa [hu] using hb (b.symm u)⟩
  have h₁ : d = 1 := by
    have hd1 := Int.le_of_dvd (by decide : (0:ℤ) < 1) (dvd_neg.mp hh)
    omega
  exact ⟨⟨p,b,fun x => by simpa [h₁] using hb x⟩,rfl⟩

namespace Section
variable (D : A.Section)
abbrev K := LinearMap.ker (A.ext D.p)
def incl : K3 →+ M := D.b.toAddMonoidHom.comp (AddMonoidHom.inl K3 ℤ)
def coord : M →+ K3 := (AddMonoidHom.fst K3 ℤ).comp D.b.symm.toAddMonoidHom

theorem incl_eq (x : K3) : D.incl x = D.b (x,0) := rfl
theorem coord_eq (x : M) : D.coord x = (D.b.symm x).1 := rfl
theorem coord_incl (x : K3) : D.coord (D.incl x) = x := by
  rw [D.coord_eq,D.incl_eq,D.b.symm_apply_apply]
theorem snd_eq (x : M) : D.p x = (D.b.symm x).2 := by
  simpa using D.hb (D.b.symm x)

theorem decomp (x : M) : x = D.incl (D.coord x) + D.p x • D.b top4 := by
  rw [D.incl_eq,D.coord_eq,D.snd_eq,← map_zsmul,← map_add]
  apply D.b.symm.injective
  rw [D.b.symm_apply_apply]
  ext <;> simp [top4]

def submetric : Metric K3 where
  g := (G.g.comp D.incl).compl₂ D.incl
  symm x y := G.symm _ _
  nn x := G.nn _
  discrete R := by
    have hi : Function.Injective D.incl := Function.LeftInverse.injective D.coord_incl
    exact (G.discrete R).preimage hi.injOn

def base : X := A.e (D.b top4)

theorem at_base : A.ext D.p D.base = 1 := by
  rw [base,A.row,D.hb]; simp [top4]

def projection : X →ₗ[ℝ] D.K :=
  (LinearMap.id - (A.ext D.p).smulRight D.base : X →ₗ[ℝ] X).codRestrict D.K
    (fun x => by simp [LinearMap.mem_ker,D.at_base])

theorem projection_eq (x : X) :
    (D.projection x : X) = x - (A.ext D.p x) • D.base := rfl

def embed : K3 →+ D.K :=
  (A.e.comp D.incl).codRestrict D.K (fun x => by
    simp [LinearMap.mem_ker,A.row,D.incl_eq,D.hb])

theorem embed_eq (x : K3) : (D.embed x : X) = A.e (D.incl x) := rfl

theorem project_row (m : M) :
    D.projection (A.e m) = D.embed (D.coord m) := by
  apply Subtype.ext
  rw [D.projection_eq,A.row,D.embed_eq,base,Int.cast_smul_eq_zsmul]
  exact sub_eq_iff_eq_add.mpr (by simpa using congrArg A.e (D.decomp m))

theorem project_id (x : D.K) : D.projection (x:X) = x := by
  apply Subtype.ext
  rw [D.projection_eq,LinearMap.mem_ker.mp x.property,zero_smul,sub_zero]

theorem spans (x : D.K) : x ∈ Submodule.span ℝ (Set.range D.embed) := by
  let W := Submodule.span ℝ (Set.range D.embed)
  have ht (u : X) : D.projection u ∈ W := by
    refine Submodule.span_induction (p := fun y _ => D.projection y ∈ W)
      ?_ ?_ ?_ ?_ (A.spans u)
    · rintro _ ⟨m,rfl⟩
      rw [D.project_row]
      exact Submodule.subset_span (Set.mem_range_self _)
    · change D.projection 0 ∈ W; rw [map_zero]; exact W.zero_mem
    · intro x y _ _ ha hb; rw [map_add]; exact W.add_mem ha hb
    · intro t y _ hy; rw [map_smul]; exact W.smul_mem t hy
  exact (D.project_id x) ▸ ht x

def extend : (K3 →+ ℤ) →+ (D.K →ₗ[ℝ] ℝ) where
  toFun f := (A.ext (f.comp D.coord)).domRestrict D.K
  map_zero' := by ext x; simp
  map_add' f g := by ext x; simp [AddMonoidHom.add_comp]

def small : Realization D.submetric D.K where
  e := D.embed
  form := (A.form.domRestrict D.K).compl₂ D.K.subtype
  ext := D.extend
  agrees u v := A.agrees _ _
  row f x := by
    change A.ext (f.comp D.coord) (A.e (D.incl x)) = _
    rw [A.row,AddMonoidHom.comp_apply,D.coord_incl]
  spans := D.spans


end Section
end Oda.Parity.Selling.Realization

