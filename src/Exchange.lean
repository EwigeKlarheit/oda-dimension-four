import Crown

/-! Unit-adjoint geometry, dimension four. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Frame
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {S : Smooth V I} {x : R4} (B : S.Frame x)

theorem pivot (i : Fin 4) (r : I) (ht : S.tight x r) (hi : S.normal r (B.d i) ≠ 0) :
    ∃ A : S.Frame x, A.b i = r ∧ ∀ j, j ≠ i → A.b j = B.b j := by
  let a : Fin 4 → I := fun k => if k=i then r else B.b k
  have ha (k) : S.tight x (a k) := by
    unfold a;split
    · exact ht
    exact B.tight k
  have sep (w : R4) (hw : ∀ k, S.normal (a k) w = 0) : w = 0 := by
    have off (k) (hk : k ≠ i) : S.normal (B.b k) w = 0 := by simpa [a,hk] using hw k
    apply B.sep
    intro k
    by_cases hk : k = i
    · subst k
      have he : S.normal r w = 0 := by simpa [a] using hw i
      rw [B.expand _ w,Finset.sum_eq_single i] at he
      · exact (mul_eq_zero.mp he).resolve_left hi
      · intro j _ hj;rw [off _ hj,mul_zero]
      simp
    exact off _ hk
  exact ⟨⟨a,ha,sep⟩,by simp [a],fun j hj => by simp [a,hj]⟩

theorem pivot_value {i : Fin 4} {r : I} {A : S.Frame x} (ha : A.b i = r)
    (ho : ∀ j, j ≠ i → A.b j = B.b j) (p : R4 →ₗ[ℝ] ℝ) (k : Fin 4) :
    p (B.d k) = (if k=i then 0 else p (A.d k)) + p (A.d i) * S.normal r (B.d k) := by
  rw [A.expand p (B.d k),←Finset.sum_erase_add _ _ (Finset.mem_univ i),ha]
  congr 1
  by_cases hk : k=i
  · rw [if_pos hk]
    exact Finset.sum_eq_zero fun j hj => by
      have hn := (Finset.mem_erase.mp hj).1
      rw [ho j hn,B.dual,hk,if_neg hn,mul_zero]
  rw [if_neg hk,Finset.sum_eq_single_of_mem k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩),
    ho k hk,B.dual,if_pos rfl,mul_one]
  intro j hj hj'
  rw [ho j (Finset.mem_erase.mp hj).1,B.dual,if_neg hj',mul_zero]

namespace Bad
variable {B} (C : B.Bad)
include C

theorem coeff [Fintype I] (hx : S.adj x) {r : I} (ht : S.tight x r) (i : Fin 4)
    (hi : S.normal r (B.d i) ≠ 0) : S.normal r (B.d i) = 1 ∨ S.normal r (B.d i) = -1 := by
  obtain ⟨A,ha,ho⟩ := B.pivot i r ht hi
  obtain ⟨k,hk⟩ := A.half hx (S.row C.e) C.frac i
  change S.normal C.e (A.d i) = _ at hk
  have he := B.pivot_value ha ho (S.normal C.e) i
  rw [if_pos rfl,zero_add,C.value,hk] at he
  let l := S.row r (C.outer i) - S.height r + 1
  have hl : S.normal r (B.d i) = (l:ℝ) := by
    have h₁ : S.normal r (embed (C.outer i)) = (S.row r (C.outer i):ℝ) := extend_at _ _
    rw [C.outer_value,map_add,show S.normal r x = _ from ht] at h₁
    unfold l;push_cast;linarith
  rw [hl] at he ⊢
  have h₂ : (l:ℝ)*(2*k+1) = 1 := by linarith
  have h₃ : l*(2*k+1) = 1 := by exact_mod_cast h₂
  exact_mod_cast Int.eq_one_or_neg_one_of_mul_eq_one h₃

theorem solitary [Fintype I] (hx : S.adj x) {r : I} (ht : S.tight x r) (i : Fin 4)
    (hi : S.normal r (B.d i) ≠ 0) (j : Fin 4) (hj : j≠i) : S.normal r (B.d j) = 0 := by
  by_contra hn
  obtain ⟨A,ha,ho⟩ := B.pivot i r ht hi
  obtain ⟨k,hk⟩ := A.half hx (S.row C.e) C.frac i
  obtain ⟨l,hl⟩ := A.half hx (S.row C.e) C.frac j
  change S.normal C.e (A.d i) = _ at hk
  change S.normal C.e (A.d j) = _ at hl
  have he := B.pivot_value ha ho (S.normal C.e) j
  rw [if_neg hj,C.value,hk,hl] at he
  rcases C.coeff hx ht j hn with h|h <;> rw [h] at he
  · have h' : 2*(l:ℝ) + 2*k = -1 := by linarith
    have : 2*l + 2*k = -1 := by exact_mod_cast h'
    omega
  have h' : 2*(l:ℝ) - 2*k = 1 := by linarith
  have : 2*l - 2*k = 1 := by exact_mod_cast h'
  omega

/-- At an exceptional vertex no additional row can be tight. -/
theorem only [Fintype I] (hx : S.adj x) (r : I) (ht : S.tight x r) : ∃ i, r = B.b i := by
  have hne : ∃ i, S.normal r (B.d i) ≠ 0 := by
    by_contra! h
    have hh := S.at_step _ _ (S.at_base r)
    rw [B.expand _ _] at hh
    simp [h] at hh
  obtain ⟨i,hi⟩ := hne
  have he (w : R4) : S.normal r w = S.normal r (B.d i)*S.normal (B.b i) w := by
    rw [B.expand _ w,Finset.sum_eq_single i]
    · intro j _ hj; rw [C.solitary hx ht i hi j hj,zero_mul]
    simp
  have hr : S.normal r x = _ := ht
  have hb : S.normal (B.b i) x = _ := B.tight i
  rcases C.coeff hx ht i hi with h|h
  · refine ⟨i,?_⟩
    by_contra hn
    obtain ⟨v,hv,hw⟩ := S.separate_rows r (B.b i) hn
    have hx' := he x
    rw [hr,h,hb] at hx'
    have hv' := he (embed v)
    rw [h,S.row_on,S.row_on,hv] at hv'
    have hh : (S.row (B.b i) v:ℝ) = S.height (B.b i) := by linarith
    have h' : S.row (B.b i) v = S.height (B.b i) := by exact_mod_cast hh
    unfold level at hw; omega
  have hv := C.tip_bound i r
  have hk : S.normal (B.b i) (embed (C.tip i)) = (S.height (B.b i):ℝ)-3 := by
    rw [C.tip_value,map_sub,map_add,map_sum,map_smul,smul_eq_mul,hb]
    simp [B.dual]
  have hx' := he x
  rw [h,hb,hr] at hx'
  rw [he (embed (C.tip i)),hk,h] at hv
  linarith

end Bad
end Oda.Concrete.Smooth.Frame
