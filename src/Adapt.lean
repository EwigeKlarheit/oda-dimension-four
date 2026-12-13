import Shortest

/-! Construct all adapted coordinates, on both the original lattice and
the ambient real vector space, from an arbitrary basis and odd class. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling.Realization

variable {M X : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]
  {G : Metric M} {A : Realization G X} {z : M}

structure Adapted (A : Realization G X) (z : M) where
  p : M →+ ℤ
  s : ℝ
  least : A.LeastRow z p s
  b : K4 ≃+ M
  hb : ∀ x, p (b x) = x.2
  o : X
  ho : A.ext p o = 1
  orth : ∀ x, A.form o x = A.ext p x / s

theorem adapted_exists [FiniteDimensional ℝ X] (h : A.Definite) (B : K4 ≃+ M)
    (hz : ∃ p : M →+ ℤ, ∃ k : ℤ, p z = 2*k+1) :
    Nonempty (A.Adapted z) := by
  obtain ⟨p,s,hp⟩ := A.least_exists h B z hz
  obtain ⟨b,hb⟩ := A.adaptedBasis B hp
  obtain ⟨o,ho,horth⟩ := A.foot h hp
  exact ⟨⟨p,s,hp,b,hb,o,ho,horth⟩⟩

namespace Adapted

variable (D : A.Adapted z)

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

def coordinates : X →ₗ[ℝ] D.K × ℝ := D.projection.prod (A.ext D.p)

def pack : D.K × ℝ →ₗ[ℝ] X :=
  D.K.subtype.comp (LinearMap.fst ℝ D.K ℝ) + (LinearMap.snd ℝ D.K ℝ).smulRight D.base

theorem pack_eq (x : D.K) (t : ℝ) : D.pack (x,t) = (x:X) + t • D.base := rfl

theorem pack_inv (x : X) : D.pack (D.coordinates x) = x := by
  change (D.projection x:X) + A.ext D.p x • D.base = x
  rw [D.projection_eq,sub_add_cancel]

theorem inv_pack (x : D.K × ℝ) : D.coordinates (D.pack x) = x := by
  rcases x with ⟨x,t⟩
  have ht : A.ext D.p (D.pack (x,t)) = t := by
    rw [D.pack_eq,map_add,map_smul,LinearMap.mem_ker.mp x.property,
      D.at_base,smul_eq_mul,mul_one,zero_add]
  apply Prod.ext _ ht
  apply Subtype.ext
  change (D.projection (D.pack (x,t)):X) = (x:X)
  rw [D.projection_eq,ht,D.pack_eq,add_sub_cancel_right]

def iso : X ≃ₗ[ℝ] D.K × ℝ :=
  LinearEquiv.mk D.coordinates D.pack D.pack_inv D.inv_pack

theorem coordinates_eq (m : M) :
    D.coordinates (A.e m) = (D.small.e (D.coord m),(D.p m:ℝ)) := by
  exact Prod.ext (D.project_row m) (A.row D.p m)

def y : D.K := ⟨D.o-D.base,by simp [LinearMap.mem_ker,D.ho,D.at_base]⟩

theorem cost_eq (x : D.K) (t : ℝ) :
    D.small.cost D.y D.s x t = A.form (D.pack (x,t)) (D.pack (x,t)) := by
  let u : D.K := x - t • D.y
  have hu : A.ext D.p (u:X) = 0 := LinearMap.mem_ker.mp u.property
  have he : D.pack (x,t) = (u:X) + t • D.o := by
    rw [D.pack_eq]
    change (x:X) + t • D.base = (x:X) - t • (D.o-D.base) + t • D.o
    rw [smul_sub]; abel
  have ho : A.form D.o (u:X) = 0 := by rw [D.orth,hu,zero_div]
  have ho' : A.form (u:X) D.o = 0 := by rw [A.symmetric,ho]
  rw [he]
  change A.form (u:X) (u:X) + t^2 / D.s = _
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    ho,ho',D.orth,D.ho]
  ring

def push (f : Cov D.K) : X →ₗ[ℝ] ℝ := f.comp D.coordinates

theorem push_eq (f : Cov D.K) (x : D.K) (t : ℝ) :
    D.push f (D.pack (x,t)) = f (x,t) := by
  rw [push,LinearMap.comp_apply,D.inv_pack]

def integerRow (f : K3 →+ ℤ) (q : ℤ) : M →+ ℤ := f.comp D.coord + q • D.p

theorem row_eq (f : K3 →+ ℤ) (q : ℤ) :
    D.push (D.small.row4 f q) = A.ext (D.integerRow f q) := by
  ext x
  refine Submodule.span_induction
    (p := fun u _ => D.push (D.small.row4 f q) u = A.ext (D.integerRow f q) u)
    ?_ ?_ ?_ ?_ (A.spans x)
  · rintro _ ⟨m,rfl⟩
    rw [push,LinearMap.comp_apply,D.coordinates_eq,D.small.row4_eval,D.small.row,A.row]
    simp [integerRow]
  · simp
  · intro u v _ _ hu hv; rw [map_add,map_add,hu,hv]
  · intro t v _ hv; rw [map_smul,map_smul,hv]

theorem integer_odd (f : K3 →+ ℤ) (q : ℤ)
    (h : ∃ k : ℤ, f (D.coord z) + q = 2*k+1) :
    ∃ k : ℤ, D.integerRow f q z = 2*k+1 := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,hj⟩ := D.least.odd
  refine ⟨k+q*j,?_⟩
  change f (D.coord z) + q*D.p z = _
  rw [hj]
  linarith

theorem shortest : D.small.Shortest (D.coord z) D.y D.s := by
  intro f q hf B hB
  apply D.least.minimal (D.integerRow f q) (D.integer_odd f q hf) B
  intro x
  obtain ⟨⟨x,t⟩,rfl⟩ := (show Function.Surjective D.pack from fun x =>
    ⟨D.coordinates x,D.pack_inv x⟩) x
  rw [← D.row_eq,D.push_eq,D.small.row4_eval,← D.cost_eq]
  exact hB x t

end Adapted
end Oda.Parity.Selling.Realization
