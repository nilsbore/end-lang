// A part of `tls.c` for Windows.

#define WIN32_LEAN_AND_MEAN
#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0a00
#include <windows.h>
#include <wincrypt.h>

// Windows decides if it trusts the other side. Its list of certificates would not be enough, since it only gets most of them when something asks for
// them, which this does. Gives NULL if all is well, or what is wrong.
static const char *ask_system(const mbedtls_x509_crt *chain, const char *host) {
    static const char *const unknown = "Windows cannot check the certificate";
    if (!chain) return unknown;
    // The first one is that of the other side, and it can send more that lead to one that is trusted.
    HCERTSTORE store = CertOpenStore(CERT_STORE_PROV_MEMORY, 0, 0, 0, NULL);
    PCCERT_CONTEXT first = NULL;
    for (const mbedtls_x509_crt *one = chain; store && one; one = one->next) {
        PCCERT_CONTEXT *kept = one == chain ? &first : NULL;
        CertAddEncodedCertificateToStore(store, X509_ASN_ENCODING, one->raw.p, (DWORD)one->raw.len, CERT_STORE_ADD_ALWAYS, kept);
    }
    const char *reason = unknown;
    LPSTR for_servers = (LPSTR)szOID_PKIX_KP_SERVER_AUTH;
    CERT_CHAIN_PARA wanted = {.cbSize = sizeof wanted};
    wanted.RequestedUsage.dwType = USAGE_MATCH_TYPE_AND;
    wanted.RequestedUsage.Usage.cUsageIdentifier = 1;
    wanted.RequestedUsage.Usage.rgpszUsageIdentifier = &for_servers;
    PCCERT_CHAIN_CONTEXT found = NULL;
    if (first && CertGetCertificateChain(NULL, first, NULL, store, &wanted, 0, NULL, &found)) {
        wchar_t *name = end_sys_wide(host);
        HTTPSPolicyCallbackData https = {{sizeof https}, AUTHTYPE_SERVER, 0, name};
        CERT_CHAIN_POLICY_PARA rules = {.cbSize = sizeof rules, .pvExtraPolicyPara = &https};
        CERT_CHAIN_POLICY_STATUS status = {.cbSize = sizeof status};
        if (CertVerifyCertificateChainPolicy(CERT_CHAIN_POLICY_SSL, found, &rules, &status)) {
            switch (status.dwError) {
                case 0: reason = NULL; break;
                case (DWORD)CERT_E_UNTRUSTEDROOT:
                case (DWORD)CERT_E_CHAINING: reason = "The certificate is not correctly signed by the trusted CA"; break;
                case (DWORD)CERT_E_CN_NO_MATCH: reason = "The certificate Common Name (CN) does not match with the expected CN"; break;
                case (DWORD)CERT_E_EXPIRED: reason = "The certificate validity has expired"; break;
                case (DWORD)CERT_E_REVOKED:
                case (DWORD)CRYPT_E_REVOKED: reason = "The certificate has been revoked (is on a CRL)"; break;
                default: reason = "Windows does not trust the certificate"; break;
            }
        }
        free(name);
        CertFreeCertificateChain(found);
    }
    if (first) CertFreeCertificateContext(first);
    if (store) CertCloseStore(store, 0);
    return reason;
}
