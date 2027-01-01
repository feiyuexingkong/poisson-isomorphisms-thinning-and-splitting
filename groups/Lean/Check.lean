import PoissonSplittingGroups

open EquivariantThinning

#print axioms Purify.LocalGain.weighted
#print axioms Purify.separate_pair
#print axioms Purify.partition
#print axioms Cube.finite_decisions

#print axioms PoissonGroups.large_block
#print axioms PoissonGroups.Scale.endpoint_gap
#print axioms PoissonGroups.translationPlan
#print axioms PoissonGroups.translationPlan_far

#print axioms PoissonGroups.groupCode
#print axioms PoissonGroups.orbit_purification

#print axioms PoissonGroups.Correction.forget
#print axioms PoissonGroups.density_integral
#print axioms PoissonGroups.coherent_layers
#print axioms PoissonGroups.compact_split
#print axioms PoissonGroups.translation_block
#print axioms PoissonGroups.process_avoid

#print axioms PoissonGroups.avoid_generate
#print axioms PoissonGroups.Block.run_read
#print axioms PoissonGroups.Block.run_meas
#print axioms PoissonGroups.Block.vector_law
#print axioms PoissonGroups.Block.run_poisson
#print axioms PoissonGroups.bounded_window_split
#print axioms PoissonGroups.WindowSplit.radius
#print axioms PoissonGroups.wilkens_remaining

#print axioms PoissonGroups.Config.counting
#print axioms PoissonGroups.Config.Poisson.unique
#print axioms PoissonGroups.Config.Poisson.restriction
#print axioms PoissonGroups.Config.poisson_iff_counts
#print axioms PoissonGroups.Subtuples.extend
#print axioms PoissonGroups.Adequate.plan
#print axioms PoissonGroups.Adequate.plan_far
#print axioms PoissonGroups.compact_theorem

#print axioms PoissonGroups.Config.fixed_void
#print axioms PoissonGroups.Config.factor_rate_le
#print axioms PoissonGroups.Config.finite_motion
#print axioms PoissonGroups.small_count_obstruction
#print axioms PoissonGroups.Config.same_color
#print axioms PoissonGroups.Local.no_full_isometry_split

#print axioms PoissonGroups.Block.poisson
#print axioms PoissonGroups.Block.law_iff
#print axioms PoissonGroups.Block.bounded_window_laws
#print axioms PoissonGroups.remaining_exhaustion
#print axioms PoissonGroups.Marked.WindowLaw.lower_bounds
#print axioms PoissonGroups.Marked.all_marked_impossible
#print axioms PoissonGroups.Block.prescribed_window
#print axioms PoissonGroups.Block.symmetry_permutation
#print axioms PoissonGroups.Signal.split

#print axioms PoissonGroups.Signal.Identified.detect
#print axioms PoissonGroups.Observable.rigid
#print axioms PoissonGroups.rigid_split
#print axioms PoissonGroups.Block.wreath_symmetry
#print axioms PoissonGroups.Block.symmetry_wreath
#print axioms PoissonGroups.Block.exact_window
#print axioms PoissonGroups.Block.exact_translations

#print axioms PoissonGroups.Frame.diffuse_code
#print axioms PoissonGroups.Affine.flat_null
#print axioms PoissonGroups.Affine.general_position
#print axioms PoissonGroups.Affine.realize
#print axioms PoissonGroups.Affine.positive
#print axioms PoissonGroups.Affine.isometric_compact
#print axioms PoissonGroups.Affine.padic
#print axioms PoissonGroups.Affine.padic_obstruction
#print axioms PoissonGroups.Affine.escape

#print axioms PoissonGroups.Config.Poisson.single_insert
#print axioms PoissonGroups.Config.Poisson.ae_insert
#print axioms PoissonGroups.Config.Poisson.all_points
#print axioms PoissonGroups.Config.Poisson.zero_one
#print axioms PoissonGroups.Config.Poisson.collapse
#print axioms PoissonGroups.Config.Poisson.intensity
#print axioms PoissonGroups.Affine.collapse
#print axioms PoissonGroups.Affine.necessary
#print axioms PoissonGroups.Affine.classification
#print axioms PoissonGroups.Affine.affine

#print axioms PoissonGroups.Decision.spare
#print axioms PoissonGroups.spare_joint
#print axioms PoissonGroups.FlatDecision.marked
#print axioms PoissonGroups.Three.funds_eventually
#print axioms PoissonGroups.Three.plan_eventually
#print axioms PoissonGroups.Three.split_of_plan
#print axioms PoissonGroups.Three.marked_split

#print axioms PoissonGroups.Block.LocalMarks.poisson
#print axioms PoissonGroups.Three.group
#print axioms PoissonGroups.Labels.draw
#print axioms PoissonGroups.Labels.Draw.independent
#print axioms PoissonGroups.Labels.many

#print axioms PoissonGroups.Binary.prepared_split

#print axioms PoissonGroups.Binary.assign_mp
#print axioms PoissonGroups.Binary.field_mp

#print axioms PoissonGroups.Binary.Nest.works
#print axioms PoissonGroups.Binary.Nest.serves
#print axioms PoissonGroups.Binary.Nest.output_local
#print axioms PoissonGroups.Binary.color_mp
#print axioms PoissonGroups.Binary.hierarchy

#print axioms PoissonGroups.Marked.WindowLaw.attained
#print axioms PoissonGroups.Binary.field_unpredictable
#print axioms PoissonGroups.Binary.MarkedHierarchy.exact
#print axioms PoissonGroups.Binary.sharp_hierarchy

#print axioms PoissonGroups.Binary.equivariant_hierarchy

#print axioms PoissonGroups.Binary.translation_preserves
#print axioms PoissonGroups.Binary.translations

#print axioms PoissonGroups.Binary.MarkedHierarchy.finitary

#print axioms PoissonGroups.Block.unroll_mp
#print axioms PoissonGroups.Block.sew_poisson
#print axioms PoissonGroups.Marked.window_law
#print axioms PoissonGroups.Tower.answers
#print axioms PoissonGroups.Tower.construct
#print axioms PoissonGroups.Tower.sharp
#print axioms PoissonGroups.Tower.sharp_remaining

#print axioms PoissonGroups.Affine.position_inj
#print axioms PoissonGroups.Affine.ready_frames
#print axioms PoissonGroups.Affine.preserves_frames
#print axioms PoissonGroups.Affine.sharp

#print axioms PoissonGroups.Marked.portion
#print axioms PoissonGroups.Marked.Competitor.forced
#print axioms PoissonGroups.Occupancy.fixed_site
#print axioms PoissonGroups.Tower.transfer
#print axioms PoissonGroups.Tower.single_lower
#print axioms PoissonGroups.Tower.upper
#print axioms PoissonGroups.Tower.codetail
#print axioms PoissonGroups.Tower.positive_risk

#print axioms Homogeneous.cloud_law
#print axioms Homogeneous.section_law
#print axioms Homogeneous.protected_law
#print axioms Homogeneous.ProtectedFamily.independent

#print axioms Homogeneous.Layout.exterior_move
#print axioms Homogeneous.Layout.selected_move
#print axioms Homogeneous.Layout.sites_meas
#print axioms Homogeneous.Layout.chartAt_stable
#print axioms Homogeneous.Layout.label_move
#print axioms Homogeneous.Layout.stationary
#print axioms Homogeneous.Pattern.success_positive
#print axioms Homogeneous.StationarySites.empty_tail
#print axioms Homogeneous.Scene.vol_unbounded
#print axioms Homogeneous.Pattern.independent
#print axioms Homogeneous.reservoir

#print axioms Homogeneous.Layout.labels_injective
#print axioms Homogeneous.Pattern.live_tail
#print axioms Homogeneous.shared_seed
#print axioms Homogeneous.SideLaw.tokens
#print axioms Homogeneous.Layout.score_law
#print axioms Homogeneous.Layout.original_void
#print axioms Homogeneous.Layout.checked_void
#print axioms Homogeneous.Layout.output_poisson
#print axioms Homogeneous.Layout.parts

#print axioms Homogeneous.Layout.determined
#print axioms Homogeneous.Layout.bounded_radius
#print axioms Homogeneous.homogeneous

#print axioms Homogeneous.Painted.independent
#print axioms Homogeneous.independent_partition

#print axioms Homogeneous.Triples.frames
#print axioms Homogeneous.Triples.marked

#print axioms PoissonGroups.finitary_of_pair
#print axioms PoissonGroups.wilkens_all

#print axioms Homogeneous.Struble.basis_exists
#print axioms Homogeneous.Struble.Basis.invariant
#print axioms Homogeneous.Struble.Basis.proper
#print axioms Homogeneous.Painted.erase_law

#print axioms Homogeneous.poisson_exists
#print axioms Homogeneous.Layout.change_owner
#print axioms Homogeneous.Layout.record_embedding
#print axioms Homogeneous.Layout.shuffle_mp

#print axioms Homogeneous.Layout.recover_input
#print axioms Homogeneous.Layout.split_iso

#print axioms Homogeneous.Layout.pack_move
#print axioms Homogeneous.Layout.split_move
#print axioms Homogeneous.Scene.net_bound
#print axioms Homogeneous.Layout.reliable
#print axioms Homogeneous.Layout.Lens.cells
#print axioms Homogeneous.Layout.both_radii
#print axioms Homogeneous.Layout.converted_radius
#print axioms Homogeneous.Layout.product_system
#print axioms Homogeneous.Layout.intensity_system
#print axioms Homogeneous.iso

#print axioms Homogeneous.rigidOpen
#print axioms Homogeneous.full_frames
#print axioms Homogeneous.riemannian_step
#print axioms Homogeneous.TangentChart.proper
#print axioms Homogeneous.TangentChart.model
#print axioms Homogeneous.euclidean_volume
#print axioms Homogeneous.riemannian

#print axioms Homogeneous.Hyperbolic.cosh_dist
#print axioms Homogeneous.Hyperbolic.geodesic
#print axioms Homogeneous.Hyperbolic.local_model
#print axioms Homogeneous.hyperbolic

#print axioms PoissonGroups.Config.Poisson.restriction_finite
#print axioms PoissonGroups.Marked.lower_finite

#print axioms PoissonGroups.Tower.no_local_mark

#print axioms Homogeneous.riemannian_connected
