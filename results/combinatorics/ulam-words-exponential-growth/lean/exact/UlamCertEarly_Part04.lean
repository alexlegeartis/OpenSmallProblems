import UlamTable

namespace OSP.UlamExact
private def t_e10 : Table := #[439804520026,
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
private theorem rows_e10_0 : checkRows (rep 1 ++ branch 1 false) t_e10 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e10_4 : checkRows (rep 1 ++ branch 1 false) t_e10 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e10_8 : checkRows (rep 1 ++ branch 1 false) t_e10 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e10_12 : checkRows (rep 1 ++ branch 1 false) t_e10 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e10_16 : checkRows (rep 1 ++ branch 1 false) t_e10 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e10_20 : checkRows (rep 1 ++ branch 1 false) t_e10 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e10_24 : checkRows (rep 1 ++ branch 1 false) t_e10 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e10_28 : checkRows (rep 1 ++ branch 1 false) t_e10 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e10_32 : checkRows (rep 1 ++ branch 1 false) t_e10 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e10_36 : checkRows (rep 1 ++ branch 1 false) t_e10 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e10_40 : checkRows (rep 1 ++ branch 1 false) t_e10 40 41=true := by decide +kernel
private theorem rows_e10 : checkRows (rep 1 ++ branch 1 false) t_e10 0 ((rep 1 ++ branch 1 false).length+1)=true :=
  (join_rows (by decide) (by decide) rows_e10_0 (join_rows (by decide) (by decide) rows_e10_4 (join_rows (by decide) (by decide) rows_e10_8 (join_rows (by decide) (by decide) rows_e10_12 (join_rows (by decide) (by decide) rows_e10_16 (join_rows (by decide) (by decide) rows_e10_20 (join_rows (by decide) (by decide) rows_e10_24 (join_rows (by decide) (by decide) rows_e10_28 (join_rows (by decide) (by decide) rows_e10_32 (join_rows (by decide) (by decide) rows_e10_36 rows_e10_40))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_e10 : checkSafe (rep 1 ++ branch 1 false) t_e10 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e10_0 : checkPrefRange (rep 1 ++ branch 1 false) t_e10 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e10_8 : checkPrefRange (rep 1 ++ branch 1 false) t_e10 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e10_16 : checkPrefRange (rep 1 ++ branch 1 false) t_e10 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e10_24 : checkPrefRange (rep 1 ++ branch 1 false) t_e10 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e10_32 : checkPrefRange (rep 1 ++ branch 1 false) t_e10 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e10_40 : checkPrefRange (rep 1 ++ branch 1 false) t_e10 40 41=true := by decide +kernel
private theorem pref_e10 : checkPrefixes (rep 1 ++ branch 1 false) t_e10 = true := (join_pref (by decide) (by decide) pre_e10_0 (join_pref (by decide) (by decide) pre_e10_8 (join_pref (by decide) (by decide) pre_e10_16 (join_pref (by decide) (by decide) pre_e10_24 (join_pref (by decide) (by decide) pre_e10_32 pre_e10_40)))))
def cert_e10 : Certified (rep 1 ++ branch 1 false) := ⟨t_e10,rows_e10,safe_e10,pref_e10⟩
end OSP.UlamExact
