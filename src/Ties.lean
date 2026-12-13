import Press

/-! Diagonal support: all changes of active slope in the open unit interval
are quantized, including at non-simple vertices. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Diagonal
variable {I : Type*}

namespace Press
variable (P : Press I)

def least (e : ℤ) (t : ℝ) (i : I) :=
  P.b i=e ∧ ∀ j, P.b j=e → P.h i t ≤ P.h j t

variable [Fintype I] {e : ℤ} {t : ℝ} {i j : I}

theorem tie (ht : -1 ≤ t ∧ t ≤ 1) (he : e=1 ∨ e= -1) (hi : P.least e t i)
    (hj : P.least e t j) : P.a j-P.a i ≤ 3 ∧ P.h i t=P.h j t := by
  have hm := le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)
  have hv := P.contact ht (P.wide_all ht) i (hi.1.symm ▸ he) (by rw [hi.1];exact hi.2)
  have hr := P.joint _ _ hv i j (hi.1.symm ▸ he)
    (by rw [hi.1];rcases he with h₁|h₁ <;> rw [h₁] <;> push_cast <;> unfold h <;> ring)
    (by rw [hi.1,hj.1,hm];rcases he with h₁|h₁ <;> rw [h₁] <;> push_cast <;> unfold h <;> ring)
  rw [hi.1,hj.1] at hr
  exact ⟨by rcases he with h₁|h₁ <;> rw [h₁] at hr <;> omega,hm⟩

theorem midtie (he : e=1 ∨ e= -1) (hi : P.least e 0 i)
    (hj : P.least e 0 j) : P.a j-P.a i ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := P.tie (by norm_num) he hi hj
  simp [h] at h₂
  obtain ⟨m,hm⟩ := P.parity i
  obtain ⟨n,hn⟩ := P.parity j
  omega

theorem breaks (ht : -1 < t ∧ t < 1) (he : e=1 ∨ e= -1) (hi : P.least e t i)
    (hj : P.least e t j) (hd : P.a i < P.a j) :
    t = -1/3 ∨ t=0 ∨ t=1/3 := by
  obtain ⟨h₁,h₂⟩ := P.tie ⟨ht.1.le,ht.2.le⟩ he hi hj
  have hc : (P.d j:ℝ)-P.d i=t*((P.a j:ℝ)-P.a i) := by unfold h at h₂;linarith
  have hp : (0:ℝ)<(P.a j:ℝ)-P.a i := by exact_mod_cast sub_pos.mpr hd
  have ha : -(P.a j-P.a i) < P.d j-P.d i := by
    have h' : -((P.a j:ℝ)-P.a i)<(P.d j:ℝ)-P.d i := by nlinarith [ht.1]
    exact_mod_cast h'
  have hb : P.d j-P.d i < P.a j-P.a i := by
    have h' : (P.d j:ℝ)-P.d i<(P.a j:ℝ)-P.a i := by nlinarith [ht.2]
    exact_mod_cast h'
  obtain ⟨m,hm⟩ := P.parity i
  obtain ⟨n,hn⟩ := P.parity j
  have hh : ((P.a j:ℝ)-P.a i=3 ∧ (P.d j:ℝ)-P.d i= -1) ∨
      ((P.a j:ℝ)-P.a i=2 ∧ (P.d j:ℝ)-P.d i=0) ∨
      ((P.a j:ℝ)-P.a i=3 ∧ (P.d j:ℝ)-P.d i=1) := by
    exact_mod_cast (show (P.a j-P.a i=3 ∧ P.d j-P.d i= -1) ∨
      (P.a j-P.a i=2 ∧ P.d j-P.d i=0) ∨
      (P.a j-P.a i=3 ∧ P.d j-P.d i=1) by omega)
  rcases hh with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] at hc
  · left;linarith
  · right;left;linarith
  · right;right;linarith

theorem segment (he : e=1 ∨ e= -1) (hne : ∃ i, P.b i=e) (x y : ℝ)
    (hx : -1 ≤ x) (hy : y ≤ 1) (hxy : x < y)
    (hgap : ∀ s : ℝ, x < s → s < y → s= -1/3 ∨ s=0 ∨ s=1/3 → False) :
    ∃ k, P.least e x k ∧ P.least e y k := by
  classical
  let G := (Finset.univ : Finset I).filter (fun i => P.b i=e)
  have hg (j : I) : j ∈ G ↔ P.b j=e := by simp [G]
  obtain ⟨u,hu⟩ := hne
  obtain ⟨v,hv,hvm⟩ := Finset.exists_min_image G (fun j => P.h j x) ⟨u,(hg u).mpr hu⟩
  let H := G.filter (fun j => P.h j x=P.h v x)
  obtain ⟨k,hk,hkm⟩ := Finset.exists_max_image H P.a
    ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨hkG,hkv⟩ := Finset.mem_filter.mp hk
  have hm (j) (hj : j ∈ G) : P.h k x ≤ P.h j x := hkv.le.trans (hvm j hj)
  refine ⟨k,⟨(hg k).mp hkG,fun j hj => hm j ((hg j).mpr hj)⟩,(hg k).mp hkG,?_⟩
  intro l hl
  by_contra! hl'
  let d (j : I) := (P.d j:ℝ)-P.d k
  let a (j : I) := (P.a j:ℝ)-P.a k
  have hs (j) (hj : j ∈ G) : x*a j ≤ d j := by
    have := hm j hj
    unfold h at this;unfold d a;linarith
  have hp (j) (hj : j ∈ G) (haj : 0 < a j) : x*a j < d j := by
    by_contra! hn
    have heq : P.h j x=P.h v x := by
      rw [←hkv];have hh := hs j hj;unfold h;unfold d a at hn hh;linarith
    have h₁ := hkm j (Finset.mem_filter.mpr ⟨hj,heq⟩)
    have h₂ : P.a k < P.a j := by exact_mod_cast sub_pos.mp haj
    omega
  obtain ⟨s,hs₁,hs₂,hgood,j,hj,hA,hEq⟩ := crossing G d a x y hxy hs hp
    ⟨l,(hg l).mpr hl,by unfold d a;unfold h at hl';linarith⟩
  have h₁ : P.least e s k := by
    refine ⟨(hg k).mp hkG,?_⟩
    intro i hi
    have hu' := hgood i ((hg i).mpr hi)
    unfold d a at hu';unfold h;linarith
  have h₂ : P.least e s j := by
    refine ⟨(hg j).mp hj,?_⟩
    intro i hi
    have hu' := h₁.2 i hi
    unfold d a at hEq;unfold h at *;linarith
  have h₃ : P.a k < P.a j := by exact_mod_cast sub_pos.mp hA
  exact hgap s hs₁ hs₂ (P.breaks ⟨hx.trans_lt hs₁,hs₂.trans_le hy⟩ he h₁ h₂ h₃)


/-- The losses incurred at the three possible interior breaks total at most
(2/3)·3 + 2 + (2/3)·3 = 6, exactly covered by the two depth bounds. -/
theorem same (he : e=1 ∨ e= -1) (hi : P.b i=e) (hj : P.b j=e) :
    0 ≤ P.h i (-1) + P.h j 1 := by
  obtain ⟨f,hf₁,hf₂⟩ := P.segment he ⟨i,hi⟩ (-1) (-1/3) (by norm_num) (by norm_num)
    (by norm_num) (by rintro _ _ _ (h|h|h) <;> linarith)
  obtain ⟨g,hg₁,hg₂⟩ := P.segment he ⟨i,hi⟩ (-1/3) 0 (by norm_num) (by norm_num)
    (by norm_num) (by rintro _ _ _ (h|h|h) <;> linarith)
  obtain ⟨k,hk₁,hk₂⟩ := P.segment he ⟨i,hi⟩ 0 (1/3) (by norm_num) (by norm_num)
    (by norm_num) (by rintro _ _ _ (h|h|h) <;> linarith)
  obtain ⟨l,hl₁,hl₂⟩ := P.segment he ⟨i,hi⟩ (1/3) 1 (by norm_num) (by norm_num)
    (by norm_num) (by rintro _ _ _ (h|h|h) <;> linarith)
  refine le_trans ?_ (add_le_add (hf₁.2 i hi) (hl₂.2 j hj))
  obtain ⟨hfg,hfg'⟩ := P.tie (by norm_num) he hf₂ hg₁
  obtain ⟨hkl,hkl'⟩ := P.tie (by norm_num) he hk₂ hl₁
  have hgk : (P.a k:ℝ)-P.a g ≤ 2 := by exact_mod_cast P.midtie he hg₂ hk₁
  have hgk' := (P.tie (by norm_num) he hg₂ hk₁).2
  have h₁ : (P.a g:ℝ)-P.a f ≤ 3 := by exact_mod_cast hfg
  have h₂ : (P.a l:ℝ)-P.a k ≤ 3 := by exact_mod_cast hkl
  have h₃ : (3:ℝ) ≤ P.d g := by exact_mod_cast P.depth g
  unfold h at hfg' hkl' hgk' ⊢;linarith

end Press
end Oda.Diagonal
