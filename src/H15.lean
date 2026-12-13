import H14

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (B A : I → Row)

theorem against (hh : P.wheel B) (ha : ∀ i, (A i).n = -(B i).n) : P.fan A := by
  intro i
  obtain ⟨e,⟨M⟩,⟨N⟩⟩ := hh i
  exact ⟨M.d,e,M.hd,by rw [ha,AddMonoidHom.neg_apply,M.de];norm_num,M.inside,
    by rw [ha,AddMonoidHom.neg_apply,M.ee,neg_zero],M.nonzero,
    M.protect hh A ha,N.protect hh A ha⟩

theorem reversal (hb : P.bounded B) (ha : ∀ i, (A i).n = -(B i).n) :
    P.bounded A := by
  intro d hd hn
  obtain ⟨i,hi⟩ := hb (-d) (P.axis.neg_mem hd) (neg_ne_zero.mpr hn)
  exact ⟨i,by rw [ha,map_neg,LinearMap.neg_apply,← map_neg];exact hi⟩

theorem pinned_meet [Fintype I] [Nonempty I] (hb : P.bounded B) (hh : P.wheel B)
    (ha : ∀ i, (A i).n = -(B i).n) (ht : P.pinned A)
    {p : R4} (hp : P.body B p) (hp' : P.body A p) :
    ∃ x, P.holds B x ∧ P.holds A x := by
  have hi := P.full A (P.reversal B A hb ha) ht (P.against B A hh ha)
  obtain ⟨x,ha',hb'⟩ := P.addition A B hi (P.of_wheel B hb hh) hp' hp
    (fun i _ => P.reaches B hh A ha hp hp' i)
  exact ⟨x,hb',ha'⟩

/-- It suffices that at one real point of B each A-bound, individually,
is satisfied with at least the margin of some A lattice point. -/
theorem cage [Fintype I] [Nonempty I] (hb : P.bounded B) (hh : P.wheel B)
    (ha : ∀ i, (A i).n = -(B i).n) {p : R4} (hp : P.body B p)
    (h : ∀ i, ∃ y, P.holds A y ∧ ((A i).s y:ℝ) ≤ (A i).r p) :
    ∃ x, P.holds B x ∧ P.holds A x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨m,hm,_⟩ := h i
  obtain ⟨c,hc,hc',hc''⟩ := P.round_offsets A ⟨m,hm⟩
  have ht : P.pinned (crop A c) := by
    intro j
    obtain ⟨y,hy,hy'⟩ := hc'' j
    refine ⟨y,⟨hy.1,?_⟩,by rw [crop_int,hy',sub_self]⟩
    intro k
    rw [crop_int];exact sub_nonneg.mpr (hc' y hy k)
  have hp' : P.body (crop A c) p := by
    refine ⟨hp.1,?_⟩
    intro j
    obtain ⟨y,hy,hy'⟩ := h j
    rw [crop_real]
    exact sub_nonneg.mpr ((show (c j:ℝ) ≤ (A j).s y by exact_mod_cast hc' y hy j).trans hy')
  obtain ⟨x,hx,hx'⟩ := P.pinned_meet B (crop A c) hb hh (fun j => ha j) ht hp hp'
  refine ⟨x,hx,hx'.1,?_⟩
  intro j
  have h' := hx'.2 j
  rw [crop_int] at h'
  exact (hc j).trans (sub_nonneg.mp h')

end Pad

end Oda.Concrete.Planar

