import UlamTable

namespace OSP.UlamExact
private def t_e41 : Table := #[1799240827561562,
86,
46,
362,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
90,
6,
22,
14,
90,
6,
22,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
90,
6,
22,
14,
10,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_0 : checkRows (rep 4 ++ branch 4 true) t_e41 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_4 : checkRows (rep 4 ++ branch 4 true) t_e41 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_8 : checkRows (rep 4 ++ branch 4 true) t_e41 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_12 : checkRows (rep 4 ++ branch 4 true) t_e41 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_16 : checkRows (rep 4 ++ branch 4 true) t_e41 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_20 : checkRows (rep 4 ++ branch 4 true) t_e41 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_24 : checkRows (rep 4 ++ branch 4 true) t_e41 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_28 : checkRows (rep 4 ++ branch 4 true) t_e41 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_32 : checkRows (rep 4 ++ branch 4 true) t_e41 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_36 : checkRows (rep 4 ++ branch 4 true) t_e41 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_40 : checkRows (rep 4 ++ branch 4 true) t_e41 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_44 : checkRows (rep 4 ++ branch 4 true) t_e41 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_48 : checkRows (rep 4 ++ branch 4 true) t_e41 48 52=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e41_52 : checkRows (rep 4 ++ branch 4 true) t_e41 52 53=true := by decide +kernel
private theorem rows_e41 : checkRows (rep 4 ++ branch 4 true) t_e41 0 ((rep 4 ++ branch 4 true).length+1)=true :=
  (join_rows (by decide) (by decide) rows_e41_0 (join_rows (by decide) (by decide) rows_e41_4 (join_rows (by decide) (by decide) rows_e41_8 (join_rows (by decide) (by decide) rows_e41_12 (join_rows (by decide) (by decide) rows_e41_16 (join_rows (by decide) (by decide) rows_e41_20 (join_rows (by decide) (by decide) rows_e41_24 (join_rows (by decide) (by decide) rows_e41_28 (join_rows (by decide) (by decide) rows_e41_32 (join_rows (by decide) (by decide) rows_e41_36 (join_rows (by decide) (by decide) rows_e41_40 (join_rows (by decide) (by decide) rows_e41_44 (join_rows (by decide) (by decide) rows_e41_48 rows_e41_52)))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_e41 : checkSafe (rep 4 ++ branch 4 true) t_e41 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e41_0 : checkPrefRange (rep 4 ++ branch 4 true) t_e41 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e41_8 : checkPrefRange (rep 4 ++ branch 4 true) t_e41 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e41_16 : checkPrefRange (rep 4 ++ branch 4 true) t_e41 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e41_24 : checkPrefRange (rep 4 ++ branch 4 true) t_e41 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e41_32 : checkPrefRange (rep 4 ++ branch 4 true) t_e41 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e41_40 : checkPrefRange (rep 4 ++ branch 4 true) t_e41 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e41_48 : checkPrefRange (rep 4 ++ branch 4 true) t_e41 48 53=true := by decide +kernel
private theorem pref_e41 : checkPrefixes (rep 4 ++ branch 4 true) t_e41 = true := (join_pref (by decide) (by decide) pre_e41_0 (join_pref (by decide) (by decide) pre_e41_8 (join_pref (by decide) (by decide) pre_e41_16 (join_pref (by decide) (by decide) pre_e41_24 (join_pref (by decide) (by decide) pre_e41_32 (join_pref (by decide) (by decide) pre_e41_40 pre_e41_48))))))
def cert_e41 : Certified (rep 4 ++ branch 4 true) := ⟨t_e41,rows_e41,safe_e41,pref_e41⟩
end OSP.UlamExact
