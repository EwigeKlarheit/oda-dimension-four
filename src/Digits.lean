import Support

/-! Unit-adjoint geometry, dimension four. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Frame
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {S : Smooth V I} {x : R4} (B : S.Frame x)

def lattice (m : Fin 4 → ℤ) := ∑ i, m i • S.row (B.b i)
def digit (p : L4 →+ ℤ) (i : Fin 4) := ⌊extend p (B.d i)⌋
def residue (p : L4 →+ ℤ) := p - B.lattice (B.digit p)
def conjugate (p : L4 →+ ℤ) := B.lattice (fun _ => 1) - p

theorem eval (m : Fin 4 → ℤ) (w : R4) :
    extend (B.lattice m) w = ∑ i, (m i : ℝ)*S.normal (B.b i) w := by
  simp only [lattice,map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul,normal]

theorem at_x (m : Fin 4 → ℤ) : Whole (extend (B.lattice m) x) := by
  refine ⟨∑ i,m i * (S.height (B.b i)-1),?_⟩
  rw [B.eval]
  push_cast
  exact Finset.sum_congr rfl (fun i _ => by rw [show S.normal (B.b i) x = _ from B.tight i])

theorem at_d (m : Fin 4 → ℤ) (k : Fin 4) : extend (B.lattice m) (B.d k) = m k := by
  simp [B.eval,B.dual]

theorem whole_sub {r s : ℝ} (hr : Whole r) (hs : Whole s) : Whole (r-s) := by
  obtain ⟨m,rfl⟩ := hr
  obtain ⟨k,rfl⟩ := hs
  exact ⟨m-k,by push_cast; rfl⟩

theorem residue_fract {p : L4 →+ ℤ} (hp : ¬Whole (extend p x)) :
    ¬Whole (extend (B.residue p) x) := by
  rw [residue,map_sub,LinearMap.sub_apply]
  intro h
  obtain ⟨k,hk⟩ := B.at_x (B.digit p)
  obtain ⟨l,hl⟩ := h
  exact hp ⟨k+l,by push_cast;linarith⟩

theorem conjugate_fract {p : L4 →+ ℤ} (hp : ¬Whole (extend p x)) :
    ¬Whole (extend (B.conjugate p) x) := by
  rw [conjugate,map_sub,LinearMap.sub_apply]
  intro h
  apply hp
  simpa only [sub_sub_cancel] using whole_sub (B.at_x (fun _ => 1)) h

theorem bounds (p : L4 →+ ℤ) (i : Fin 4) :
    0 ≤ extend (B.residue p) (B.d i) ∧ extend (B.residue p) (B.d i) < 1 := by
  rw [residue,map_sub,LinearMap.sub_apply,B.at_d,digit]
  constructor <;> linarith [Int.floor_le (extend p (B.d i)),Int.lt_floor_add_one (extend p (B.d i))]

theorem comp (p : L4 →+ ℤ) (i : Fin 4) :
    extend (B.conjugate p) (B.d i) = 1 - extend p (B.d i) := by
  rw [conjugate,map_sub,LinearMap.sub_apply,B.at_d,Int.cast_one]

theorem nonzero {p : L4 →+ ℤ} (hp : ¬Whole (extend p x)) (v : V) :
    ∃ i, 0 < S.level (B.b i) v := by
  by_contra! h
  have h₁ (i) : S.row (B.b i) v = S.height (B.b i) := by
    have := h i
    unfold level at this
    have := S.on_vertex (B.b i) v
    omega
  let y : L4 := v.val + ∑ i,S.step v (B.b i)
  have he : x = embed y := by
    apply B.ext
    intro i
    rw [show S.normal (B.b i) x = _ from B.tight i]
    dsimp [y]
    rw [map_add,map_sum,map_add,S.row_on,h₁,map_sum,Finset.sum_eq_single i]
    · rw [S.at_step _ _ (h₁ i)]; ring
    · intro j _ hji
      exact S.off_step _ _ _ (h₁ i) (B.injective.ne hji.symm)
    simp
  exact hp ⟨p y, by rw [he,extend_at]⟩

end Oda.Concrete.Smooth.Frame
