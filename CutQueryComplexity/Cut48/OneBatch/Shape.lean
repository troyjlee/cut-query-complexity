import CutQueryComplexity.Cut48.OneBatch.Gadget

namespace CutQueryComplexity.Cut48.OneBatch
open scoped Classical
noncomputable section

theorem clique_weight_ge_one {k : ℕ} (x : Table k) (a : Address k) (g : Fin 3)
    {u v : Fin (CliqueSize k)} (h : u ≠ v) :
    1 ≤ (graph x a).w (C g u) (C g v) := by
  rcases lt_or_gt_of_ne h with huv | hvu
  · simp [graph, dataGraph, knownGraph, ofOriented, dataArc, knownArc, huv]
    split <;> norm_num
  · rw [(graph x a).symm]
    simp [graph, dataGraph, knownGraph, ofOriented, dataArc, knownArc, hvu]
    split <;> norm_num

theorem cut_ge_rect {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    {S U T : Finset V} (hU : U ⊆ S) (hT : T ⊆ Sᶜ)
    (hw : ∀ u ∈ U, ∀ v ∈ T, 1 ≤ G.w u v) :
    (U.card : ℝ) * (T.card : ℝ) ≤ G.cut S := by
  calc
    _ = ∑ u ∈ U, ∑ _v ∈ T, (1 : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ u ∈ U, ∑ v ∈ T, G.w u v :=
      Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hw u hu v hv
    _ ≤ ∑ u ∈ U, ∑ v ∈ Sᶜ, G.w u v :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg hT (fun v _ _ => G.nonneg u v)
    _ ≤ G.cut S :=
      Finset.sum_le_sum_of_subset_of_nonneg hU
        (fun u _ _ => Finset.sum_nonneg fun v _ => G.nonneg u v)

def cliqueEmbedding {k : ℕ} (g : Fin 3) : Fin (CliqueSize k) ↪ Vertex k :=
  ⟨C g, by intro u v h; simpa [C] using h⟩

theorem split_clique_cut {k : ℕ} (x : Table k) (a : Address k)
    (S : Finset (Vertex k)) (g : Fin 3) {u v : Fin (CliqueSize k)}
    (hu : C g u ∈ S) (hv : C g v ∉ S) :
    (2 : ℝ) * k < (graph x a).cut S := by
  let F := Finset.univ.filter fun w : Fin (CliqueSize k) => C g w ∈ S
  have hf : ∀ w, w ∈ F ↔ C g w ∈ S := by intro; simp [F]
  let I := F.map (cliqueEmbedding g)
  let O := Fᶜ.map (cliqueEmbedding g)
  have hI : I ⊆ S := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    exact (hf w).mp hw
  have hO : O ⊆ Sᶜ := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    simp only [Finset.mem_compl, hf] at hw
    exact Finset.mem_compl.mpr hw
  have hcut := cut_ge_rect (graph x a) hI hO (by
    intro y hy z hz
    have hy' := hI hy
    have hz' := Finset.mem_compl.mp (hO hz)
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hz
    apply clique_weight_ge_one
    intro h
    subst j
    exact hz' hy')
  have hp : 0 < F.card := Finset.card_pos.mpr ⟨u, (hf u).mpr hu⟩
  have hq : 0 < Fᶜ.card := Finset.card_pos.mpr ⟨v, Finset.mem_compl.mpr (by simpa [hf] using hv)⟩
  have hsum : F.card + Fᶜ.card = 4*k+4 := by
    simpa using Finset.card_add_card_compl F
  have hpr : (1 : ℝ) ≤ F.card := by exact_mod_cast (show 1 ≤ F.card by omega)
  have hqr : (1 : ℝ) ≤ Fᶜ.card := by exact_mod_cast (show 1 ≤ Fᶜ.card by omega)
  have hm := mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr hqr)
  have hsumr : (F.card : ℝ) + Fᶜ.card = 4 * (k : ℝ) + 4 := by exact_mod_cast hsum
  dsimp [I, O] at hcut
  rw [Finset.card_map, Finset.card_map] at hcut
  nlinarith


def IsData {k : ℕ} : Vertex k → Prop
  | .inl _ => False
  | .inr _ => True

theorem spoke_weight {k : ℕ} (x : Table k) (a : Address k)
    (v : Vertex k) (hv : IsData v) (u : Fin (CliqueSize k)) :
    (graph x a).w v (C (primary a v) u) = 1 := by
  rcases v with ⟨g,i⟩ | (⟨i,b⟩ | ⟨j,b⟩) <;>
  simp [IsData, graph, dataGraph, knownGraph, ofOriented, dataArc, knownArc] at *

theorem separated_spokes_cut {k : ℕ} (x : Table k) (a : Address k)
    (S : Finset (Vertex k)) (v : Vertex k) (hv : IsData v) (hin : v ∈ S)
    (hdis : ∀ w, C (primary a v) w ∉ S) :
    (2 : ℝ) * k < (graph x a).cut S := by
  let T := Finset.univ.map (cliqueEmbedding (k := k) (primary a v))
  have hT : T ⊆ Sᶜ := by
    intro u hu
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_compl.mpr (hdis w)
  have h := cut_ge_rect (graph x a) (U := {v}) (T := T) (by simpa using hin) hT (by
    intro u hu w hw
    have : u = v := Finset.mem_singleton.mp hu
    subst u
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hw
    simp only [cliqueEmbedding, Function.Embedding.coeFn_mk]
    exact (spoke_weight x a v hv z).ge)
  have hsize : (CliqueSize k : ℝ) ≤ (graph x a).cut S := by simpa [T] using h
  unfold CliqueSize at hsize
  push_cast at hsize
  linarith

/-- Every cut at most the fixed rival cost respects both cliques and designated attachments. -/
theorem canonical_of_small_cut {k : ℕ} (x : Table k) (a : Address k)
    (S : Finset (Vertex k)) (hS : (graph x a).cut S ≤ 2 * (k : ℝ)) :
    ∃ U : Finset (Fin 3), S = canonical a U := by
  have hClique : ∀ g w, C g w ∈ S ↔ C g 0 ∈ S := by
    intro g w
    constructor <;> intro hi
    · by_contra ho
      exact not_lt_of_ge hS (split_clique_cut x a S g hi ho)
    · by_contra ho
      exact not_lt_of_ge hS (split_clique_cut x a S g hi ho)
  have hData : ∀ v, IsData v → (v ∈ S ↔ C (primary a v) 0 ∈ S) := by
    intro v hdata
    constructor <;> intro hi
    · by_contra ho
      exact not_lt_of_ge hS (separated_spokes_cut x a S v hdata hi
        (fun w hw => ho ((hClique _ w).mp hw)))
    · by_contra ho
      have hgt := separated_spokes_cut x a Sᶜ v hdata (Finset.mem_compl.mpr ho)
        (fun w hw => Finset.mem_compl.mp hw ((hClique _ w).mpr hi))
      rw [WeightedGraph.cut_compl] at hgt
      exact not_lt_of_ge hS hgt
  refine ⟨Finset.univ.filter (fun g : Fin 3 => C g 0 ∈ S), ?_⟩
  ext v
  simp only [mem_canonical, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases v with ⟨g,w⟩ | (⟨i,b⟩ | ⟨j,b⟩)
  · exact hClique g w
  · exact hData (L i b) trivial
  · exact hData (R j b) trivial

end
end CutQueryComplexity.Cut48.OneBatch
