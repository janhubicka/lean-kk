import Kk.IndependentSmallCoverSearch
import Kk.IndependentSmallCertificate
import Kk.IndependentSmallAgeDictionary
import Kk.IndependentSmallTransitionDictionary
import Kk.IndependentSmallPrivateSplit
import Kk.IndependentSmallCompatibleSplit
import Kk.IndependentSmallSplitChronology
import Kk.IndependentSmallOrderedSplit
import Kk.IndependentSmallCheckpoint
import Kk.IndependentSmallCheckpointTransitions
import Kk.IndependentSmallTerminalFront
import Kk.IndependentSmallTerminalCompletion
import Kk.IndependentSmallTerminalEvents
import Kk.IndependentSmallNativeHistory

#print axioms Kk.independentSmallClip_strict
#print axioms Kk.independentSmall_lower_below_clip
#print axioms Kk.independentSmall_cover_iff_maximal_clip
#print axioms Kk.IndependentSmall.nil_mem_histories
#print axioms Kk.IndependentSmall.cons_mem_histories
#print axioms Kk.IndependentSmall.mem_histories_iff
#print axioms Kk.IndependentSmall.countFuel_eq_card
#print axioms Kk.IndependentSmall.measure_pos_of_not_terminal
#print axioms Kk.IndependentSmall.countFuel_eq_lookup
#print axioms Kk.IndependentSmall.accepts_length_le_measure
#print axioms Kk.IndependentSmall.mem_histories_measure_iff
#print axioms Kk.IndependentSmall.history_card_eq_lookup
#print axioms Kk.IndependentSmall.tripleCertificate_good
#print axioms Kk.IndependentSmall.initial1_in_certificate
#print axioms Kk.IndependentSmall.initial2_in_certificate
#print axioms Kk.IndependentSmall.initial3_in_certificate
#print axioms Kk.IndependentSmall.independent1_history_card
#print axioms Kk.IndependentSmall.independent2_history_card
#print axioms Kk.IndependentSmall.independent3_history_card
#print axioms Kk.IndependentSmall.independent3_split_subtotals
#print axioms Kk.IndependentSmall.independent2_split_subtotals

#check @Kk.IndependentSmall.supportMask_image
#print axioms Kk.IndependentSmall.supportMask_image
#check @Kk.IndependentSmall.supportMask_injective
#print axioms Kk.IndependentSmall.supportMask_injective
#check @Kk.IndependentSmall.encodeWeight_image
#print axioms Kk.IndependentSmall.encodeWeight_image
#check @Kk.IndependentSmall.mass_encodeWeight
#print axioms Kk.IndependentSmall.mass_encodeWeight
#check @Kk.IndependentSmall.supportMask_mem
#print axioms Kk.IndependentSmall.supportMask_mem
#check @Kk.IndependentSmall.supportMask_surj
#print axioms Kk.IndependentSmall.supportMask_surj
#check @Kk.IndependentSmall.encodeWeight_mem
#print axioms Kk.IndependentSmall.encodeWeight_mem
#check @Kk.IndependentSmall.encodeWeight_surj
#print axioms Kk.IndependentSmall.encodeWeight_surj
#check @Kk.IndependentSmall.feasible_encodeWeight_iff
#print axioms Kk.IndependentSmall.feasible_encodeWeight_iff
#check @Kk.IndependentSmall.maxList_le_iff
#print axioms Kk.IndependentSmall.maxList_le_iff
#check @Kk.IndependentSmall.canonicalValue_eq
#print axioms Kk.IndependentSmall.canonicalValue_eq
#check @Kk.IndependentSmall.capacity_map_masks
#print axioms Kk.IndependentSmall.capacity_map_masks
#check @Kk.IndependentSmall.canonical_length
#print axioms Kk.IndependentSmall.canonical_length
#check @Kk.IndependentSmall.readAge_canonical
#print axioms Kk.IndependentSmall.readAge_canonical
#check @Kk.IndependentSmall.readAge_injective_of_length
#print axioms Kk.IndependentSmall.readAge_injective_of_length
#check @Kk.IndependentSmall.encodeAge_length
#print axioms Kk.IndependentSmall.encodeAge_length
#check @Kk.IndependentSmall.readAge_encodeAge
#print axioms Kk.IndependentSmall.readAge_encodeAge
#check @Kk.IndependentSmall.readAge_bounds
#print axioms Kk.IndependentSmall.readAge_bounds
#check @Kk.IndependentSmall.readAge_isAge_iff
#print axioms Kk.IndependentSmall.readAge_isAge_iff
#check @Kk.IndependentSmall.legal_readAge
#print axioms Kk.IndependentSmall.legal_readAge

#check @Kk.IndependentSmall.profileLE_iff_ageLe
#print axioms Kk.IndependentSmall.profileLE_iff_ageLe
#check @Kk.IndependentSmall.profileLT_iff_ageLt
#print axioms Kk.IndependentSmall.profileLT_iff_ageLt
#check @Kk.IndependentSmall.readAge_clipRaw
#print axioms Kk.IndependentSmall.readAge_clipRaw
#check @Kk.IndependentSmall.readAge_clip
#print axioms Kk.IndependentSmall.readAge_clip
#check @Kk.IndependentSmall.mem_clips_iff
#print axioms Kk.IndependentSmall.mem_clips_iff
#check @Kk.IndependentSmall.mem_clips_length
#print axioms Kk.IndependentSmall.mem_clips_length
#check @Kk.IndependentSmall.mem_clips_iff_realClip
#print axioms Kk.IndependentSmall.mem_clips_iff_realClip
#check @Kk.IndependentSmall.mem_covers_iff
#print axioms Kk.IndependentSmall.mem_covers_iff
#check @Kk.IndependentSmall.mem_covers_iff_ageCover
#print axioms Kk.IndependentSmall.mem_covers_iff_ageCover
#check @Kk.IndependentSmall.realCover_exists_table
#print axioms Kk.IndependentSmall.realCover_exists_table
#check @Kk.IndependentSmall.supportMask_singleton
#print axioms Kk.IndependentSmall.supportMask_singleton
#check @Kk.IndependentSmall.supportMask_testBit
#print axioms Kk.IndependentSmall.supportMask_testBit
#check @Kk.IndependentSmall.supportMask_insert_eq
#print axioms Kk.IndependentSmall.supportMask_insert_eq
#check @Kk.IndependentSmall.codeReady_iff_real
#print axioms Kk.IndependentSmall.codeReady_iff_real
#check @Kk.IndependentSmall.deleteMap_eq_succAbove
#print axioms Kk.IndependentSmall.deleteMap_eq_succAbove
#check @Kk.IndependentSmall.supportMask_delete_image
#print axioms Kk.IndependentSmall.supportMask_delete_image
#check @Kk.IndependentSmall.readAge_codeProfile
#print axioms Kk.IndependentSmall.readAge_codeProfile
#check @Kk.IndependentSmall.supportMask_split_image
#print axioms Kk.IndependentSmall.supportMask_split_image
#check @Kk.IndependentSmall.supportMask_positive_singleton_iff
#print axioms Kk.IndependentSmall.supportMask_positive_singleton_iff
#check @Kk.IndependentSmall.readAge_splitProfile
#print axioms Kk.IndependentSmall.readAge_splitProfile

#check @Kk.IndependentSmall.rowCheck_iff
#print axioms Kk.IndependentSmall.rowCheck_iff

#check @Kk.IndependentSmall.statePresent_iff
#print axioms Kk.IndependentSmall.statePresent_iff
#check @Kk.k4_canonical_singleton_cap_two
#print axioms Kk.k4_canonical_singleton_cap_two
#check @Kk.k4_singleton_cap_two_is_age
#print axioms Kk.k4_singleton_cap_two_is_age
#check @Kk.lowerPhysical_private_split_pool
#print axioms Kk.lowerPhysical_private_split_pool
#check @Kk.lowerPhysical_private_split_age
#print axioms Kk.lowerPhysical_private_split_age

#check @Kk.lowerPhysical_compatible_private_daughter
#print axioms Kk.lowerPhysical_compatible_private_daughter
#check @Kk.lowerPhysical_same_child_parent
#print axioms Kk.lowerPhysical_same_child_parent
#check @Kk.lowerPhysical_compatible_front_split
#print axioms Kk.lowerPhysical_compatible_front_split

#check @Kk.lowerPhysical_readAge_map
#print axioms Kk.lowerPhysical_readAge_map
#check @Kk.lowerPhysical_readAge_agree_below
#print axioms Kk.lowerPhysical_readAge_agree_below
#check @Kk.lowerPhysical_readAge_positive_singleton_le_two
#print axioms Kk.lowerPhysical_readAge_positive_singleton_le_two
#check @Kk.lowerPhysical_supportImage_section
#print axioms Kk.lowerPhysical_supportImage_section
#check @Kk.lowerPhysical_supportImage_avoids
#print axioms Kk.lowerPhysical_supportImage_avoids
#check @Kk.lowerPhysical_target_front_split_intervals
#print axioms Kk.lowerPhysical_target_front_split_intervals

#check @Kk.lowerPhysical_parent_swap
#print axioms Kk.lowerPhysical_parent_swap
#check @Kk.lowerPhysical_supportImage_parent_swap
#print axioms Kk.lowerPhysical_supportImage_parent_swap
#check @Kk.lowerPhysical_split_age_swap
#print axioms Kk.lowerPhysical_split_age_swap
#check @Kk.lowerPhysical_target_sorted_after_split
#print axioms Kk.lowerPhysical_target_sorted_after_split
#check @Kk.lowerPhysical_compatible_ordered_front_split
#print axioms Kk.lowerPhysical_compatible_ordered_front_split
#check @Kk.lowerPhysical_compatible_chronological_front_split
#print axioms Kk.lowerPhysical_compatible_chronological_front_split

#check @Kk.independentPastZeros_refine
#print axioms Kk.independentPastZeros_refine
#check @Kk.independentPast_insert
#print axioms Kk.independentPast_insert
#check @Kk.independentSmall_codeReady_erasure
#print axioms Kk.independentSmall_codeReady_erasure
#check @Kk.lowerPhysical_readAge_zero_cut
#print axioms Kk.lowerPhysical_readAge_zero_cut
#check @Kk.independentCheckpoint_code
#print axioms Kk.independentCheckpoint_code

#check @Kk.independentCheckpoint_root
#print axioms Kk.independentCheckpoint_root
#check @Kk.independentCheckpoint_cover
#print axioms Kk.independentCheckpoint_cover
#check @Kk.IndependentSmall.orderedSplit_label_data
#print axioms Kk.IndependentSmall.orderedSplit_label_data
#check @Kk.IndependentSmall.readAge_splitProfile_clipped
#print axioms Kk.IndependentSmall.readAge_splitProfile_clipped
#check @Kk.independentCheckpoint_split
#print axioms Kk.independentCheckpoint_split

#check @Kk.terminalDescends_map
#print axioms Kk.terminalDescends_map
#check @Kk.terminalDescends_empty
#print axioms Kk.terminalDescends_empty
#check @Kk.terminalDescends_level
#print axioms Kk.terminalDescends_level
#check @Kk.lowerPhysical_same_level_common_extension
#print axioms Kk.lowerPhysical_same_level_common_extension
#check @Kk.lowerPhysical_lex_asymm
#print axioms Kk.lowerPhysical_lex_asymm
#check @Kk.lowerPhysical_fin_bijection_labels
#print axioms Kk.lowerPhysical_fin_bijection_labels
#check @Kk.terminalDescends_unique_labels
#print axioms Kk.terminalDescends_unique_labels
#check @Kk.terminalFrontAt_unique
#print axioms Kk.terminalFrontAt_unique
#check @Kk.terminalFrontReader_eq
#print axioms Kk.terminalFrontReader_eq
#check @Kk.terminalFrontProfile_eq
#print axioms Kk.terminalFrontProfile_eq
#check @Kk.terminalFrontAt_interval
#print axioms Kk.terminalFrontAt_interval
#check @Kk.terminalDescends_insert_code
#print axioms Kk.terminalDescends_insert_code

#check @Kk.IndependentSmall.outgoing_cases
#print axioms Kk.IndependentSmall.outgoing_cases
#check @Kk.IndependentSmall.certificate_successor_present
#print axioms Kk.IndependentSmall.certificate_successor_present
#check @Kk.IndependentSmall.encodeAge_readAge
#print axioms Kk.IndependentSmall.encodeAge_readAge
#check @Kk.IndependentSmall.readAge_codeProfile_image
#print axioms Kk.IndependentSmall.readAge_codeProfile_image
#check @Kk.TerminalCompletion.frontAt
#print axioms Kk.TerminalCompletion.frontAt
#check @Kk.independentCheckpoint_terminal_completion
#print axioms Kk.independentCheckpoint_terminal_completion

#check @Kk.IndependentSmall.outgoing_remaining
#print axioms Kk.IndependentSmall.outgoing_remaining
#check @Kk.IndependentSmall.step_eq_of_observation
#print axioms Kk.IndependentSmall.step_eq_of_observation
#check @Kk.IndependentSmall.accepted_observations_injective
#print axioms Kk.IndependentSmall.accepted_observations_injective
#check @Kk.chosenLabel_eq
#print axioms Kk.chosenLabel_eq
#check @Kk.terminalEvent_of_fronts
#print axioms Kk.terminalEvent_of_fronts
#check @Kk.terminalEvent_neutral
#print axioms Kk.terminalEvent_neutral
#check @Kk.terminalEvent_cover
#print axioms Kk.terminalEvent_cover
#check @Kk.terminalEvent_split
#print axioms Kk.terminalEvent_split
#check @Kk.terminalEvent_code
#print axioms Kk.terminalEvent_code
#check @Kk.orderedSplit_adjacent_parent_unique
#print axioms Kk.orderedSplit_adjacent_parent_unique
#check @Kk.terminalSplitLabel_duplicated
#print axioms Kk.terminalSplitLabel_duplicated
#check @Kk.terminalCodeLabel_unique_terminal
#print axioms Kk.terminalCodeLabel_unique_terminal
#check @Kk.terminalFrontReader_congr_active
#print axioms Kk.terminalFrontReader_congr_active
#check @Kk.terminalEvent_congr_active
#print axioms Kk.terminalEvent_congr_active
#check @Kk.scanObservations_append
#print axioms Kk.scanObservations_append
#check @Kk.scanObservations_congr
#print axioms Kk.scanObservations_congr
#check @Kk.scanObservations_none
#print axioms Kk.scanObservations_none
#check @Kk.scanObservations_one
#print axioms Kk.scanObservations_one

#check @Kk.terminalCutFront_le
#print axioms Kk.terminalCutFront_le
#check @Kk.terminalCutFront_age
#print axioms Kk.terminalCutFront_age
#check @Kk.terminal_lex_ne
#print axioms Kk.terminal_lex_ne
#check @Kk.terminal_sorted_injective
#print axioms Kk.terminal_sorted_injective
#check @Kk.terminalFrontAt_of_descends
#print axioms Kk.terminalFrontAt_of_descends
#check @Kk.terminalFrontAt_cut_sorted
#print axioms Kk.terminalFrontAt_cut_sorted
#check @Kk.terminalFrontAt_cut_interval
#print axioms Kk.terminalFrontAt_cut_interval
#check @Kk.terminalCutFront_split_before_ext
#print axioms Kk.terminalCutFront_split_before_ext
#check @Kk.terminalFrontAt_split_before
#print axioms Kk.terminalFrontAt_split_before
#check @Kk.terminalFrontAt_split_after
#print axioms Kk.terminalFrontAt_split_after
#check @Kk.terminalCutFront_split_parent_ext
#print axioms Kk.terminalCutFront_split_parent_ext
#check @Kk.terminalEvent_insert_earlier
#print axioms Kk.terminalEvent_insert_earlier

-- Actual terminal trace: no assumed word equality.
#check @Kk.scanObservations_interval_append
#print axioms Kk.scanObservations_interval_append
#check @Kk.terminalEvent_cut_neutral
#print axioms Kk.terminalEvent_cut_neutral
#check @Kk.terminalScan_cover
#print axioms Kk.terminalScan_cover
#check @Kk.terminalScan_split
#print axioms Kk.terminalScan_split
#check @Kk.terminalFrontAt_insert_earlier
#print axioms Kk.terminalFrontAt_insert_earlier
#check @Kk.terminalScan_code
#print axioms Kk.terminalScan_code
#check @Kk.terminalEvent_after_all
#print axioms Kk.terminalEvent_after_all
#check @Kk.terminalScan_extend
#print axioms Kk.terminalScan_extend
#check @Kk.terminalScan_root_eq_word
#print axioms Kk.terminalScan_root_eq_word
#check @Kk.independentCheckpoint_terminal_trace
#print axioms Kk.independentCheckpoint_terminal_trace
#check @Kk.independent_root_terminal_observations
#print axioms Kk.independent_root_terminal_observations

-- Ordinary unordered independent-triple lower bound (candidate).
#check @Kk.IndependentSmall.IndependentCopy.map_comp
#print axioms Kk.IndependentSmall.IndependentCopy.map_comp
#check @Kk.IndependentSmall.unavoidable_le_degree_bound
#print axioms Kk.IndependentSmall.unavoidable_le_degree_bound
#check @Kk.IndependentSmall.degreeLE_of_mutual_embeddings
#print axioms Kk.IndependentSmall.degreeLE_of_mutual_embeddings
#check @Kk.IndependentSmall.originalCodeSet_eq
#print axioms Kk.IndependentSmall.originalCodeSet_eq
#check @Kk.IndependentSmall.tripleHistoryOfWord_eq
#print axioms Kk.IndependentSmall.tripleHistoryOfWord_eq
#check @Kk.IndependentSmall.tripleHistoriesOccur_constructed
#print axioms Kk.IndependentSmall.tripleHistoriesOccur_constructed
#check @Kk.IndependentSmall.tripleUnavoidable_constructed
#print axioms Kk.IndependentSmall.tripleUnavoidable_constructed
#check @Kk.IndependentSmall.independentTriple_lower
#print axioms Kk.IndependentSmall.independentTriple_lower

-- Generic retained-word and sharp-palette upper-bound reduction.
#check @Kk.independentWordSize_positive
#print axioms Kk.independentWordSize_positive
#check @Kk.IndependentRetainedWordRealization.word_positive
#print axioms Kk.IndependentRetainedWordRealization.word_positive
#check @Kk.IndependentRetainedWordRealization.wordOffset_lt
#print axioms Kk.IndependentRetainedWordRealization.wordOffset_lt
#check @Kk.IndependentRetainedWordRealization.position_bounds
#print axioms Kk.IndependentRetainedWordRealization.position_bounds
#check @Kk.IndependentRetainedWordRealization.position_event
#print axioms Kk.IndependentRetainedWordRealization.position_event
#check @Kk.IndependentRetainedWordRealization.position_strictMono
#print axioms Kk.IndependentRetainedWordRealization.position_strictMono
#check @Kk.IndependentRetainedWordRealization.position_at
#print axioms Kk.IndependentRetainedWordRealization.position_at
#check @Kk.IndependentRetainedWordRealization.position_range
#print axioms Kk.IndependentRetainedWordRealization.position_range
#check @Kk.IndependentRetainedWordRealization.position_coding_iff
#print axioms Kk.IndependentRetainedWordRealization.position_coding_iff
#check @Kk.IndependentRetainedWordRealization.graph_eq
#print axioms Kk.IndependentRetainedWordRealization.graph_eq
#check @Kk.IndependentRetainedWordRealization.fullCode_eq
#print axioms Kk.IndependentRetainedWordRealization.fullCode_eq
#check @Kk.IndependentRetainedWordRealization.codingPrefix_eq
#print axioms Kk.IndependentRetainedWordRealization.codingPrefix_eq
#check @Kk.NativeIndependentTuple.indices_mem
#print axioms Kk.NativeIndependentTuple.indices_mem
#check @Kk.NativeIndependentTuple.indices_strictMono
#print axioms Kk.NativeIndependentTuple.indices_strictMono
#check @Kk.NativeIndependentTuple.selectedCode_mem
#print axioms Kk.NativeIndependentTuple.selectedCode_mem
#check @Kk.NativeIndependentTuple.exists_common_source
#print axioms Kk.NativeIndependentTuple.exists_common_source
#check @Kk.NativeIndependentTuple.sourceCode_eq_of_word
#print axioms Kk.NativeIndependentTuple.sourceCode_eq_of_word
#check @Kk.nativeIndependent_history_orbits
#print axioms Kk.nativeIndependent_history_orbits
#check @Kk.nativeIndependent_GPlus_colour_bound
#print axioms Kk.nativeIndependent_GPlus_colour_bound
#check @Kk.IndependentSmall.nativeTriple_colour_bound_of_source_history
#print axioms Kk.IndependentSmall.nativeTriple_colour_bound_of_source_history
#check @Kk.IndependentSmall.independentTriple_upper_of_source_history
#print axioms Kk.IndependentSmall.independentTriple_upper_of_source_history

-- Native full-support local transitions for independent upper bound.
#check @Kk.ResolvedLiveStage.saturatedCode_independent_support
#print axioms Kk.ResolvedLiveStage.saturatedCode_independent_support
#check @Kk.ResolvedEventCertificate.independent_code_ready
#print axioms Kk.ResolvedEventCertificate.independent_code_ready
#check @Kk.ResolvedEventCertificate.independent_code_table
#print axioms Kk.ResolvedEventCertificate.independent_code_table
#check @Kk.k4_singleton_cap_two_cover_or_eq
#print axioms Kk.k4_singleton_cap_two_cover_or_eq
#check @Kk.rawCliqueBlockBound_marker_eq
#print axioms Kk.rawCliqueBlockBound_marker_eq
#check @Kk.ResolvedEventCertificate.marker_independent_descriptor
#print axioms Kk.ResolvedEventCertificate.marker_independent_descriptor
#check @Kk.ResolvedEventCertificate.independent_aux_descriptor
#print axioms Kk.ResolvedEventCertificate.independent_aux_descriptor
#check @Kk.resolvedTargetAge_pullback_columns
#print axioms Kk.resolvedTargetAge_pullback_columns
#check @Kk.ResolvedEventCertificate.independent_split_table
#print axioms Kk.ResolvedEventCertificate.independent_split_table
#check @Kk.IndependentSmall.nativeCover_table_mem
#print axioms Kk.IndependentSmall.nativeCover_table_mem
#check @Kk.IndependentSmall.outgoing_cover_intro
#print axioms Kk.IndependentSmall.outgoing_cover_intro
#check @Kk.IndependentSmall.outgoing_split_intro
#print axioms Kk.IndependentSmall.outgoing_split_intro
#check @Kk.IndependentSmall.outgoing_code_intro
#print axioms Kk.IndependentSmall.outgoing_code_intro

-- Projection of the actual chronology to the ordered occupied branches.
#check @Kk.NativeIndependentTuple.frontAt_initial
#print axioms Kk.NativeIndependentTuple.frontAt_initial
#check @Kk.NativeIndependentTuple.frontAt_no_split_step
#print axioms Kk.NativeIndependentTuple.frontAt_no_split_step
#check @Kk.NativeIndependentTuple.frontAt_marker_split
#print axioms Kk.NativeIndependentTuple.frontAt_marker_split
#check @Kk.NativeIndependentTuple.frontAt_selected_code
#print axioms Kk.NativeIndependentTuple.frontAt_selected_code
#check @Kk.NativeIndependentTuple.frontAt_step
#print axioms Kk.NativeIndependentTuple.frontAt_step
#check @Kk.NativeIndependentTuple.exists_native_history
#print axioms Kk.NativeIndependentTuple.exists_native_history
