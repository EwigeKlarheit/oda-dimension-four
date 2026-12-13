import H16

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (B : I → Row)

theorem lean_edge (hf : P.free B) (hp : P.broad B) (i : I) :
    ∃ p, P.body B p ∧ (B i).r p = 0 ∧ (∀ j, (B j).r p = 0 → i=j) ∧
      ∃ d ∈ P.axis, extend (B i).n d ≠ 0 := by
  obtain ⟨q,hq,hq'⟩ := hp
  obtain ⟨x,hx,hi,hs⟩ := hf i
  have ht := hq' i
  let t := (B i).r q / ((B i).r q - (B i).r x)
  have hp' : 0 < (B i).r q - (B i).r x := by linarith
  have ht₀ : 0 < t := div_pos ht hp'
  have ht₁ : t < 1 := (div_lt_one hp').mpr (by linarith)
  let p := q+t • (x-q)
  have he : (B i).r p = 0 := by
    rw [Row.interpolate]
    have h : t*((B i).r q - (B i).r x) = (B i).r q := div_mul_cancel₀ _ hp'.ne'
    linarith
  have hu (j) (hj : j ≠ i) : 0 < (B j).r p := by
    rw [Row.interpolate]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht₁) (hq' j))
      (mul_nonneg ht₀.le (hs j hj))
  refine ⟨p,⟨P.add_axis hq (P.axis.smul_mem t (P.diff hx hq)),?_⟩,he,
    fun j h => by by_contra hn;exact (hu j (Ne.symm hn)).ne' h,
    _,P.diff hq hx,by rw [Row.diff_real];exact hp'.ne'⟩
  intro j
  by_cases hj : j=i
  · subst j;exact he.ge
  exact (hu j hj).le

def room := ∀ X : Row, ∃ d ∈ P.axis, d ≠ 0 ∧ extend X.n d = 0

theorem side_ends [Fintype I] (hr : P.room) (hb : P.bounded B) (hf : P.free B)
    (hp : P.broad B) (i : I) :
    ∃ (x y : R4) (k l : I), P.body B x ∧ P.body B y ∧ x ≠ y ∧
      (B i).r x = 0 ∧ (B i).r y = 0 ∧
      (B k).r x = 0 ∧ (B l).r y = 0 ∧
      0 < (B k).r y ∧ 0 < (B l).r x := by
  obtain ⟨p,hp,hi,hj,_⟩ := P.lean_edge B hf hp i
  obtain ⟨u,hu,hu',hv⟩ := hr (B i)
  obtain ⟨a,l,ha,hx,hl,hl'⟩ := P.hit B hb hu hu' hp
  obtain ⟨b,k,hb,hy,hk,hk'⟩ := P.hit B hb (P.axis.neg_mem hu) (neg_ne_zero.mpr hu') hp
  have hl₀ : 0 < (B l).r p := (hp.2 l).lt_of_ne (fun h => by
    have h' := hj l h.symm;subst l;exact hl.ne hv)
  rw [map_neg] at hk
  have hk₀ : 0 < (B k).r p := (hp.2 k).lt_of_ne (fun h => by
    have h' := hj k h.symm;subst k;rw [hv] at hk;linarith)
  have hk₁ : 0 < (B k).r (p+a • u) := by
    rw [Row.along]
    exact add_pos_of_pos_of_nonneg hk₀ (mul_nonneg ha (by linarith))
  have hl₁ : 0 < (B l).r (p+b • (-u)) := by
    rw [Row.along,map_neg]
    exact add_pos_of_pos_of_nonneg hl₀ (mul_nonneg hb (neg_nonneg.mpr hl.le))
  refine ⟨_,_,k,l,hy,hx,fun h => hk₁.ne' (h ▸ hk'),?_,?_,hk',hl',hk₁,hl₁⟩ <;>
    rw [Row.along,hi] <;> simp [hv]

end Pad

end Oda.Concrete.Planar

