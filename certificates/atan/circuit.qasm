OPENQASM 3.0;
include "stdgates.inc";
qubit[20] q;
// 0
cx q[6], q[0];
// 1
cx q[6], q[12];
// 2
sdg q[6];
h q[6];
cx q[12], q[6];
tdg q[6];
cx q[0], q[6];
t q[6];
cx q[12], q[6];
tdg q[6];
cx q[0], q[6];
t q[6];
h q[6];
s q[6];
// 3
cx q[7], q[1];
// 4
cx q[7], q[6];
// 5
sdg q[7];
h q[7];
cx q[6], q[7];
tdg q[7];
cx q[1], q[7];
t q[7];
cx q[6], q[7];
tdg q[7];
cx q[1], q[7];
t q[7];
h q[7];
s q[7];
// 6
cx q[8], q[2];
// 7
cx q[8], q[7];
// 8
sdg q[8];
h q[8];
cx q[7], q[8];
tdg q[8];
cx q[2], q[8];
t q[8];
cx q[7], q[8];
tdg q[8];
cx q[2], q[8];
t q[8];
h q[8];
s q[8];
// 9
cx q[9], q[3];
// 10
cx q[9], q[8];
// 11
sdg q[9];
h q[9];
cx q[8], q[9];
tdg q[9];
cx q[3], q[9];
t q[9];
cx q[8], q[9];
tdg q[9];
cx q[3], q[9];
t q[9];
h q[9];
s q[9];
// 12
cx q[10], q[4];
// 13
cx q[10], q[9];
// 14
sdg q[10];
h q[10];
cx q[9], q[10];
tdg q[10];
cx q[4], q[10];
t q[10];
cx q[9], q[10];
tdg q[10];
cx q[4], q[10];
t q[10];
h q[10];
s q[10];
// 15
cx q[10], q[5];
// 16
sdg q[10];
h q[10];
tdg q[10];
cx q[4], q[10];
t q[10];
cx q[9], q[10];
tdg q[10];
cx q[4], q[10];
t q[10];
cx q[9], q[10];
h q[10];
s q[10];
// 17
cx q[10], q[9];
// 18
cx q[9], q[4];
// 19
sdg q[9];
h q[9];
tdg q[9];
cx q[3], q[9];
t q[9];
cx q[8], q[9];
tdg q[9];
cx q[3], q[9];
t q[9];
cx q[8], q[9];
h q[9];
s q[9];
// 20
cx q[9], q[8];
// 21
cx q[8], q[3];
// 22
sdg q[8];
h q[8];
tdg q[8];
cx q[2], q[8];
t q[8];
cx q[7], q[8];
tdg q[8];
cx q[2], q[8];
t q[8];
cx q[7], q[8];
h q[8];
s q[8];
// 23
cx q[8], q[7];
// 24
cx q[7], q[2];
// 25
sdg q[7];
h q[7];
tdg q[7];
cx q[1], q[7];
t q[7];
cx q[6], q[7];
tdg q[7];
cx q[1], q[7];
t q[7];
cx q[6], q[7];
h q[7];
s q[7];
// 26
cx q[7], q[6];
// 27
cx q[6], q[1];
// 28
sdg q[6];
h q[6];
tdg q[6];
cx q[0], q[6];
t q[6];
cx q[12], q[6];
tdg q[6];
cx q[0], q[6];
t q[6];
cx q[12], q[6];
h q[6];
s q[6];
// 29
cx q[6], q[12];
// 30
cx q[12], q[0];
// 31
cx q[11], q[5];
// 32
cx q[9], q[12];
// 33
cx q[9], q[13];
// 34
cx q[9], q[14];
// 35
cx q[9], q[15];
// 36
cx q[9], q[16];
// 37
cx q[9], q[5];
// 38
sdg q[17];
h q[17];
cx q[8], q[17];
tdg q[17];
cx q[9], q[17];
t q[17];
cx q[8], q[17];
tdg q[17];
cx q[9], q[17];
t q[17];
h q[17];
s q[17];
// 39
cx q[17], q[12];
// 40
cx q[12], q[13];
// 41
sdg q[12];
h q[12];
cx q[7], q[12];
tdg q[12];
cx q[17], q[12];
t q[12];
cx q[7], q[12];
tdg q[12];
cx q[17], q[12];
t q[12];
h q[12];
s q[12];
// 42
cx q[12], q[13];
// 43
sdg q[17];
h q[17];
tdg q[17];
cx q[9], q[17];
t q[17];
cx q[8], q[17];
tdg q[17];
cx q[9], q[17];
t q[17];
cx q[8], q[17];
h q[17];
s q[17];
// 44
cx q[10], q[14];
// 45
cx q[10], q[15];
// 46
cx q[10], q[16];
// 47
cx q[10], q[5];
// 48
sdg q[17];
h q[17];
cx q[10], q[17];
tdg q[17];
cx q[11], q[17];
t q[17];
cx q[10], q[17];
tdg q[17];
cx q[11], q[17];
t q[17];
h q[17];
s q[17];
// 49
cx q[17], q[12];
// 50
cx q[17], q[13];
// 51
cx q[17], q[14];
// 52
cx q[17], q[15];
// 53
cx q[17], q[16];
// 54
cx q[17], q[5];
// 55
sdg q[12];
h q[12];
cx q[7], q[12];
tdg q[12];
cx q[17], q[12];
t q[12];
cx q[7], q[12];
tdg q[12];
cx q[17], q[12];
t q[12];
h q[12];
s q[12];
// 56
sdg q[18];
h q[18];
cx q[8], q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
cx q[8], q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
h q[18];
s q[18];
// 57
cx q[18], q[12];
// 58
sdg q[13];
h q[13];
cx q[7], q[13];
tdg q[13];
cx q[18], q[13];
t q[13];
cx q[7], q[13];
tdg q[13];
cx q[18], q[13];
t q[13];
h q[13];
s q[13];
// 59
sdg q[18];
h q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
cx q[8], q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
cx q[8], q[18];
h q[18];
s q[18];
// 60
sdg q[18];
h q[18];
cx q[9], q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
cx q[9], q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
h q[18];
s q[18];
// 61
cx q[18], q[14];
// 62
cx q[18], q[15];
// 63
cx q[18], q[16];
// 64
cx q[18], q[5];
// 65
sdg q[12];
h q[12];
cx q[7], q[12];
tdg q[12];
cx q[18], q[12];
t q[12];
cx q[7], q[12];
tdg q[12];
cx q[18], q[12];
t q[12];
h q[12];
s q[12];
// 66
sdg q[19];
h q[19];
cx q[8], q[19];
tdg q[19];
cx q[18], q[19];
t q[19];
cx q[8], q[19];
tdg q[19];
cx q[18], q[19];
t q[19];
h q[19];
s q[19];
// 67
sdg q[12];
h q[12];
cx q[7], q[12];
tdg q[12];
cx q[19], q[12];
t q[12];
cx q[7], q[12];
tdg q[12];
cx q[19], q[12];
t q[12];
h q[12];
s q[12];
// 68
sdg q[19];
h q[19];
tdg q[19];
cx q[18], q[19];
t q[19];
cx q[8], q[19];
tdg q[19];
cx q[18], q[19];
t q[19];
cx q[8], q[19];
h q[19];
s q[19];
// 69
sdg q[18];
h q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
cx q[9], q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
cx q[9], q[18];
h q[18];
s q[18];
// 70
sdg q[17];
h q[17];
tdg q[17];
cx q[11], q[17];
t q[17];
cx q[10], q[17];
tdg q[17];
cx q[11], q[17];
t q[17];
cx q[10], q[17];
h q[17];
s q[17];
// 71
cx q[12], q[0];
// 72
cx q[12], q[17];
// 73
sdg q[12];
h q[12];
cx q[17], q[12];
tdg q[12];
cx q[0], q[12];
t q[12];
cx q[17], q[12];
tdg q[12];
cx q[0], q[12];
t q[12];
h q[12];
s q[12];
// 74
cx q[13], q[1];
// 75
cx q[13], q[12];
// 76
sdg q[13];
h q[13];
cx q[12], q[13];
tdg q[13];
cx q[1], q[13];
t q[13];
cx q[12], q[13];
tdg q[13];
cx q[1], q[13];
t q[13];
h q[13];
s q[13];
// 77
cx q[14], q[2];
// 78
cx q[14], q[13];
// 79
sdg q[14];
h q[14];
cx q[13], q[14];
tdg q[14];
cx q[2], q[14];
t q[14];
cx q[13], q[14];
tdg q[14];
cx q[2], q[14];
t q[14];
h q[14];
s q[14];
// 80
cx q[15], q[3];
// 81
cx q[15], q[14];
// 82
sdg q[15];
h q[15];
cx q[14], q[15];
tdg q[15];
cx q[3], q[15];
t q[15];
cx q[14], q[15];
tdg q[15];
cx q[3], q[15];
t q[15];
h q[15];
s q[15];
// 83
cx q[16], q[4];
// 84
cx q[16], q[15];
// 85
sdg q[16];
h q[16];
cx q[15], q[16];
tdg q[16];
cx q[4], q[16];
t q[16];
cx q[15], q[16];
tdg q[16];
cx q[4], q[16];
t q[16];
h q[16];
s q[16];
// 86
cx q[16], q[5];
// 87
sdg q[16];
h q[16];
tdg q[16];
cx q[4], q[16];
t q[16];
cx q[15], q[16];
tdg q[16];
cx q[4], q[16];
t q[16];
cx q[15], q[16];
h q[16];
s q[16];
// 88
cx q[16], q[15];
// 89
cx q[15], q[4];
// 90
sdg q[15];
h q[15];
tdg q[15];
cx q[3], q[15];
t q[15];
cx q[14], q[15];
tdg q[15];
cx q[3], q[15];
t q[15];
cx q[14], q[15];
h q[15];
s q[15];
// 91
cx q[15], q[14];
// 92
cx q[14], q[3];
// 93
sdg q[14];
h q[14];
tdg q[14];
cx q[2], q[14];
t q[14];
cx q[13], q[14];
tdg q[14];
cx q[2], q[14];
t q[14];
cx q[13], q[14];
h q[14];
s q[14];
// 94
cx q[14], q[13];
// 95
cx q[13], q[2];
// 96
sdg q[13];
h q[13];
tdg q[13];
cx q[1], q[13];
t q[13];
cx q[12], q[13];
tdg q[13];
cx q[1], q[13];
t q[13];
cx q[12], q[13];
h q[13];
s q[13];
// 97
cx q[13], q[12];
// 98
cx q[12], q[1];
// 99
sdg q[12];
h q[12];
tdg q[12];
cx q[0], q[12];
t q[12];
cx q[17], q[12];
tdg q[12];
cx q[0], q[12];
t q[12];
cx q[17], q[12];
h q[12];
s q[12];
// 100
cx q[12], q[17];
// 101
cx q[17], q[0];
// 102
sdg q[17];
h q[17];
cx q[10], q[17];
tdg q[17];
cx q[11], q[17];
t q[17];
cx q[10], q[17];
tdg q[17];
cx q[11], q[17];
t q[17];
h q[17];
s q[17];
// 103
sdg q[18];
h q[18];
cx q[9], q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
cx q[9], q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
h q[18];
s q[18];
// 104
sdg q[19];
h q[19];
cx q[8], q[19];
tdg q[19];
cx q[18], q[19];
t q[19];
cx q[8], q[19];
tdg q[19];
cx q[18], q[19];
t q[19];
h q[19];
s q[19];
// 105
sdg q[12];
h q[12];
tdg q[12];
cx q[19], q[12];
t q[12];
cx q[7], q[12];
tdg q[12];
cx q[19], q[12];
t q[12];
cx q[7], q[12];
h q[12];
s q[12];
// 106
sdg q[19];
h q[19];
tdg q[19];
cx q[18], q[19];
t q[19];
cx q[8], q[19];
tdg q[19];
cx q[18], q[19];
t q[19];
cx q[8], q[19];
h q[19];
s q[19];
// 107
sdg q[12];
h q[12];
tdg q[12];
cx q[18], q[12];
t q[12];
cx q[7], q[12];
tdg q[12];
cx q[18], q[12];
t q[12];
cx q[7], q[12];
h q[12];
s q[12];
// 108
cx q[18], q[16];
// 109
cx q[18], q[15];
// 110
cx q[18], q[14];
// 111
sdg q[18];
h q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
cx q[9], q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
cx q[9], q[18];
h q[18];
s q[18];
// 112
sdg q[18];
h q[18];
cx q[8], q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
cx q[8], q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
h q[18];
s q[18];
// 113
sdg q[13];
h q[13];
tdg q[13];
cx q[18], q[13];
t q[13];
cx q[7], q[13];
tdg q[13];
cx q[18], q[13];
t q[13];
cx q[7], q[13];
h q[13];
s q[13];
// 114
cx q[18], q[12];
// 115
sdg q[18];
h q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
cx q[8], q[18];
tdg q[18];
cx q[17], q[18];
t q[18];
cx q[8], q[18];
h q[18];
s q[18];
// 116
sdg q[12];
h q[12];
tdg q[12];
cx q[17], q[12];
t q[12];
cx q[7], q[12];
tdg q[12];
cx q[17], q[12];
t q[12];
cx q[7], q[12];
h q[12];
s q[12];
// 117
cx q[17], q[16];
// 118
cx q[17], q[15];
// 119
cx q[17], q[14];
// 120
cx q[17], q[13];
// 121
cx q[17], q[12];
// 122
sdg q[17];
h q[17];
tdg q[17];
cx q[11], q[17];
t q[17];
cx q[10], q[17];
tdg q[17];
cx q[11], q[17];
t q[17];
cx q[10], q[17];
h q[17];
s q[17];
// 123
cx q[10], q[16];
// 124
cx q[10], q[15];
// 125
cx q[10], q[14];
// 126
sdg q[17];
h q[17];
cx q[8], q[17];
tdg q[17];
cx q[9], q[17];
t q[17];
cx q[8], q[17];
tdg q[17];
cx q[9], q[17];
t q[17];
h q[17];
s q[17];
// 127
cx q[12], q[13];
// 128
sdg q[12];
h q[12];
tdg q[12];
cx q[17], q[12];
t q[12];
cx q[7], q[12];
tdg q[12];
cx q[17], q[12];
t q[12];
cx q[7], q[12];
h q[12];
s q[12];
// 129
cx q[12], q[13];
// 130
cx q[17], q[12];
// 131
sdg q[17];
h q[17];
tdg q[17];
cx q[9], q[17];
t q[17];
cx q[8], q[17];
tdg q[17];
cx q[9], q[17];
t q[17];
cx q[8], q[17];
h q[17];
s q[17];
// 132
cx q[9], q[16];
// 133
cx q[9], q[15];
// 134
cx q[9], q[14];
// 135
cx q[9], q[13];
// 136
cx q[9], q[12];
