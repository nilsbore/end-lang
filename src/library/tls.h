// Settings of Mbed TLS for `std.tls`, after its own ones.

// These count something in variables that all threads share, for tests that nobody runs here.
#undef MBEDTLS_SELF_TEST
// Not used, and what is not there cannot have mistakes.
#undef MBEDTLS_DEBUG_C
#undef MBEDTLS_SSL_RENEGOTIATION
