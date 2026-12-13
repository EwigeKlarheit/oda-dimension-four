import M198

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {c d:ℤ}

variable {ξ:Bool}
variable {F G:Tone} {x₀ x₁ y₀ y₁:L4} {r s' k' ρ:ℝ}

namespace Tests39
theorem weak_strict {D:Set L4} (hD:D.Finite) (hF:∀x∈D,0≤F x) (e:0<F x):
    ∃n:L4→+ℤ,(∀x∈D,0≤n x) ∧ 0<n x:=by
  have h₀:{v∈D|F v=0}.Finite:=hD.subset (fun _ h=>h.1)
  have h₁:({x}∪{v∈D|0<F v}).Finite:=(Set.finite_singleton _).union (hD.subset (fun _ h=>h.1))
  obtain ⟨n,h,e'⟩:=solve_linear h₀.toFinset h₁ (F:=F) (by rintro y (rfl|h);exact e;exact h.2)
    (fun y hy=>(h₀.mem_toFinset.mp hy).2)
  refine ⟨n,?_,h x (.inl rfl)⟩
  intro y hy
  rcases (hF y hy).eq_or_lt with f|f
  · exact (e' y (h₀.mem_toFinset.mpr ⟨hy,f.symm⟩)).ge
  exact (h y (.inr ⟨hy,f⟩)).le
end Tests39

theorem Team.tone_pair [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    {l d:α} (hne:d≠l) (hc:B d=B l) (hf:S.Loud i F) (e:F (X l)≤F (X d))
    (hx:Summit (S.RingSites z i (B l)) F x): F (X l)<F x:=by
  by_contra! hn
  obtain ⟨u,hu,h⟩:∃u,S.row i u=0 ∧ 0<F u:=by
    obtain ⟨u,hu,h⟩:=hf
    rcases h.lt_or_gt with g|g
    · exact ⟨-u,by rw[map_neg,hu,neg_zero],by rw[map_neg];exact neg_pos.mpr g⟩
    exact ⟨u,hu,g⟩
  have hd:=(finite_ring R.one (B l)).image (fun y=>X l-y)
  have he:=(finite_ring R.one (B l)).image (fun y=>X d-y)
  obtain ⟨n,H,hp⟩:=Tests39.weak_strict (hd.union he) (F:=F) (by
    rintro _ (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
    · rw[map_sub];exact sub_nonneg.mpr ((hx.2 y hy).trans hn)
    rw[map_sub];exact sub_nonneg.mpr (((hx.2 y hy).trans hn).trans e)) h
  refine A.no_common R (n:=n) (Team.reaches_of_site_bound R ?_) (Team.reaches_of_site_bound R ?_)
    hne.symm hc ⟨u,hu,hp.ne'⟩
  · intro y hy
    have hy':=H (X l-y) (.inl ⟨y,hy,rfl⟩)
    rw[map_sub] at hy';omega
  intro y hy
  rw[hc] at hy
  have hy':=H (X d-y) (.inr ⟨y,hy,rfl⟩)
  rw[map_sub] at hy';omega

end Oda.Concrete.Smooth

