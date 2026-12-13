import L68

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

omit [Fintype I] in
theorem InnerRim.adjusted {p:R4} (H:S.InnerRim i j p) (hh:S.Arch i j h):
    0≤S.adjusted i j p h:=by
  have hs:1≤S.floors p h:=Int.le_floor.mpr (by rw [Int.cast_one];exact H.inside _ hh.side)
  unfold Smooth.adjusted;split <;>omega

omit [Fintype I] in
theorem InnerRim.mask {p:R4} (_H:S.InnerRim i j p)
    (A:∀v:V,∀h k,S.Board v i j h k→ S.Stamp i j h k p) :
    S.Mask i j 0 1 (S.adjusted i j p):=by
  intro v h k M
  obtain ⟨x,hx,hh,hk⟩:=(A _ _ _ M).corner
  exact ⟨x,hx.1,hx.2.1,hh,hk,fun l _=>hx.adjusted l⟩

theorem tender_shelf (S:Smooth V I) (i j:I) (q:I→ℤ) : S.Tender i j 0 1 q:=by
  intro v h k M hn
  rcases M.switch.tender_i hn with ⟨m,hm,he⟩|e
  · exact .inl ⟨m,hm,he.turn⟩
  exact .inr (fun x hx=>e _ ⟨hx.1,hx.2.2,hx.2.1⟩)

theorem InnerRim.deal {p:R4} (H:S.InnerRim i j p)
    (A:∀v:V,∀h k,S.Board v i j h k→S.Stamp i j h k p):
    ∃x∈S.plank i j 0 1,p-embed x∈hull V:=by
  obtain ⟨hn,v,hi,hj⟩:=H.side
  obtain ⟨h,k,M⟩:=board_of hn hi hj
  exact M.puncture (u':=1) (v':=0) p (by simp [H.sum]) (by simp [H.tight]) (fun _ _ _ N=>N.unit)
    (q:=S.adjusted i j p) (fun l _=>S.adjusted_le _ _ _ _)
    (fun _ _ _ N=>⟨0,0,N.switch.unit.switch,H.adjusted N.arch,H.adjusted N.swap.arch⟩)
    (H.mask A) (S.tender_shelf _ _ _)

end Oda.Concrete.Smooth

