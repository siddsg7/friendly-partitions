import Assembly

/- Standalone statement for review. Both sides must be nonempty. No catalog
   theorem, graph hypothesis beyond regularity, or numerical premise is used. -/

theorem friendly_partitions_degree_seven :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree 7 →
      ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧ ∀ v,
        ((G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A))).card ≥
        ((G.neighborFinset v).filter (fun w => ¬ (w ∈ A ↔ v ∈ A))).card :=
  PrefixEstimates.assembled

#print axioms friendly_partitions_degree_seven
